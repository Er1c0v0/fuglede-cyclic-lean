module
public import Fuglede.Dense

public section
namespace Independent
open FugledeCyclic

theorem sample_range : Range3 11 13 139 := by
  constructor <;> decide

/-- A parameter specialization. This does not enumerate the subsets. -/
theorem sample_11_13_139 {A B : Finset (ZMod 395095129)}
    (hc : A.card = 19877) (hs : IsSpectralPair 395095129 A B) :
    ∃ T : Finset (ZMod 395095129), Function.Bijective
      (fun z : A × T => z.1.val + z.2.val) := by
  have ht := dense_tiles sample_range (by decide : 395095129 = (11*13*139)^2) hc hs
  obtain ⟨T,hT⟩ := ht.1
  exact ⟨T,hT.bijective⟩

end Independent
