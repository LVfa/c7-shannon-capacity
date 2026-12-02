import DAGLocal
import DAGChunks0
import DAGChunks1
import DAGChunks2
import DAGChunks3
import DAGChunks4
namespace C7DAG
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem all_parents_checked : allRows (rowOK 2401) 0 parents = true :=
  (allRows_join row_chunk0
      (allRows_join row_chunk1
      (allRows_join row_chunk2
      (allRows_join row_chunk3
      (allRows_join row_chunk4
      (allRows_join row_chunk5
      (allRows_join row_chunk6
      (allRows_join row_chunk7
      (allRows_join row_chunk8
      (allRows_join row_chunk9
      (allRows_join row_chunk10
      (allRows_join row_chunk11
      (allRows_join row_chunk12
      (allRows_join row_chunk13
      (allRows_join row_chunk14
      (allRows_join row_chunk15
      (allRows_join row_chunk16
      (allRows_join row_chunk17
      (allRows_join row_chunk18
      (allRows_join row_chunk19
      (allRows_join row_chunk20
      (allRows_join row_chunk21
      (allRows_join row_chunk22
      (allRows_join row_chunk23
      (allRows_join row_chunk24
      (allRows_join row_chunk25
      (allRows_join row_chunk26
      (allRows_join row_chunk27
      (allRows_join row_chunk28
      (allRows_join row_chunk29
      (allRows_join row_chunk30
      (allRows_join row_chunk31
      (allRows_join row_chunk32
      (allRows_join row_chunk33
      (allRows_join row_chunk34
      (allRows_join row_chunk35
      (allRows_join row_chunk36
      (allRows_join row_chunk37
      (show allRows (rowOK 2401) 2401 [] = true from rfl)))))))))))))))))))))))))))))))))))))))

theorem total_volume : mass = claimedMass :=
  (sum_join mass_chunk0
      (sum_join mass_chunk1
      (sum_join mass_chunk2
      (sum_join mass_chunk3
      (sum_join mass_chunk4
      (sum_join mass_chunk5
      (sum_join mass_chunk6
      (sum_join mass_chunk7
      (sum_join mass_chunk8
      (sum_join mass_chunk9
      (sum_join mass_chunk10
      (sum_join mass_chunk11
      (sum_join mass_chunk12
      (sum_join mass_chunk13
      (sum_join mass_chunk14
      (sum_join mass_chunk15
      (sum_join mass_chunk16
      (sum_join mass_chunk17
      (sum_join mass_chunk18
      (sum_join mass_chunk19
      (sum_join mass_chunk20
      (sum_join mass_chunk21
      (sum_join mass_chunk22
      (sum_join mass_chunk23
      (sum_join mass_chunk24
      (sum_join mass_chunk25
      (sum_join mass_chunk26
      (sum_join mass_chunk27
      (sum_join mass_chunk28
      (sum_join mass_chunk29
      (sum_join mass_chunk30
      (sum_join mass_chunk31
      (sum_join mass_chunk32
      (sum_join mass_chunk33
      (sum_join mass_chunk34
      (sum_join mass_chunk35
      (sum_join mass_chunk36
      (sum_join mass_chunk37
      (show (([] : List Nat).map rowVolume).sum = 0 from rfl)))))))))))))))))))))))))))))))))))))))

theorem number_of_rectangles : rectCount = 22001 :=
  (sum_join count_chunk0
      (sum_join count_chunk1
      (sum_join count_chunk2
      (sum_join count_chunk3
      (sum_join count_chunk4
      (sum_join count_chunk5
      (sum_join count_chunk6
      (sum_join count_chunk7
      (sum_join count_chunk8
      (sum_join count_chunk9
      (sum_join count_chunk10
      (sum_join count_chunk11
      (sum_join count_chunk12
      (sum_join count_chunk13
      (sum_join count_chunk14
      (sum_join count_chunk15
      (sum_join count_chunk16
      (sum_join count_chunk17
      (sum_join count_chunk18
      (sum_join count_chunk19
      (sum_join count_chunk20
      (sum_join count_chunk21
      (sum_join count_chunk22
      (sum_join count_chunk23
      (sum_join count_chunk24
      (sum_join count_chunk25
      (sum_join count_chunk26
      (sum_join count_chunk27
      (sum_join count_chunk28
      (sum_join count_chunk29
      (sum_join count_chunk30
      (sum_join count_chunk31
      (sum_join count_chunk32
      (sum_join count_chunk33
      (sum_join count_chunk34
      (sum_join count_chunk35
      (sum_join count_chunk36
      (sum_join count_chunk37
      (show (([] : List Nat).map numChildren).sum = 0 from rfl)))))))))))))))))))))))))))))))))))))))

#print axioms all_parents_checked
#print axioms total_volume
#print axioms all_token_edges_checked
end C7DAG
