import Lean

namespace FastSearch2027

def tri (k : Nat) : Nat := k*(k+1)/2
def H (t : Nat) : Nat := (tri ((t+1)/2))^2
def B (t : Nat) : Nat := 3*H t+2
def N : Nat := 10^23

def primeAux (p d fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel+1 => if d*d>p then true else if p%d=0 then false else primeAux p (d+1) fuel

def primeTest (p : Nat) : Bool :=
  p≥2 && primeAux p 2 245

def primes : List Nat := (List.range 60000).filter primeTest

def strip (p x : Nat) : Nat × Nat :=
  if h : 1<p ∧ 0<x ∧ x%p=0 then
    let (r,e) := strip p (x/p)
    (r,e+1)
  else (x,0)
termination_by x
decreasing_by exact Nat.div_lt_self h.2.1 h.1

def stripAll : List Nat → Nat → Nat → Nat × Nat
  | [], x, d => (x,d)
  | p::ps, x, d =>
    let (r,e) := strip p x
    stripAll ps r (d*(e+1))

def remainderPow (q x : Nat) : Nat :=
  if h : 1<q ∧ q≤x then 2*remainderPow q (x/q) else 1
termination_by x
decreasing_by exact Nat.div_lt_self (Nat.lt_of_lt_of_le (by omega) h.2) h.1

def smallPrimes (q : Nat) : List Nat := primes.takeWhile (· < q)

def U (q x : Nat) : Nat :=
  let (r,d) := stripAll (smallPrimes q) x 1
  H (d * remainderPow q r)

def W (q x : Nat) : List Nat :=
  let (r,d) := stripAll (smallPrimes q) x 1
  let lo := if r==1 then 1 else 2
  let hi := remainderPow q r
  (List.range (hi+1-lo)).map (fun j => H (d*(j+lo)))

def testPair (m t i : Nat) : Bool :=
  let n := m-i
  if n=0 ∨ n=2027 ∨ n<H t+2 then true else
  let j := (i+1)%3
  let k := (i+2)%3
  let x := n+j
  let y := n+k
  let z := n-H t
  if U 37 x + U 37 y < z then true else
  let u := W 211 x
  let v := W 211 y
  !u.any (fun a => v.any (fun b => a+b==z))

def test (m t : Nat) : Bool :=
  if m>B t ∨ m<H t+2 then true else
    testPair m t 0 && testPair m t 1 && testPair m t 2

def expsAux (p m t e fuel : Nat) : List Nat :=
  match fuel with
  | 0 => []
  | fuel+1 =>
    let x := m*p^e
    if x>N ∨ (p≥17 ∧ x>B ((e+1)*t)) then [] else
      e :: expsAux p m t (e+1) fuel

def exps (p m t : Nat) : List Nat := expsAux p m t 1 80

def scan (m t : Nat) : List Nat → Bool
  | [] => test m t
  | p::ps =>
    if p≥17 ∧ m*p>B (2*t) then test m t else
    scan m t ps && (exps p m t).all (fun e => scan (m*p^e) ((e+1)*t) ps)

-- Native compiler computation, not an external program.
def result : Bool := scan 1 1 primes

end FastSearch2027
