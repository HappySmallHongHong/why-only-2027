import FastSearch2027
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem fast_result_true : FastSearch2027.result = true := by native_decide
#print axioms fast_result_true
