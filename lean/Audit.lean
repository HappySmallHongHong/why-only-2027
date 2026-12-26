import NativeFullTheorem

-- The cardinality is taken over the original quadruples, with no search premise.
theorem audit_quadruples (n : ℕ) :
    (0 < n ∧
      (OriginalCount.quadruples n).card ^ 2 +
      (OriginalCount.quadruples (n + 1)).card ^ 2 +
      (OriginalCount.quadruples (n + 2)).card ^ 2 = n) ↔ n = 2027 :=
  original_equation_unique n

#check OriginalCount.quadruples_iff
#print OriginalCount.quadruples
#print OriginalFinal2027.OriginalSol
#print axioms OriginalCount.originalF_eq
#print axioms OriginalFinal2027.original_uniqueness_of_result
#print axioms FastBridge.result_eq
#print axioms fast_result_true
#print axioms audit_quadruples
