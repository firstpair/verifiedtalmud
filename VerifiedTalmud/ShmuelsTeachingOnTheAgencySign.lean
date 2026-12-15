import VerifiedTalmud.Catalog
/-! 104a:15. The reporting formula runs from Rav Yehuda to Shmuel. The cited words introduce Shmuel. Model the continuation on 104b conditionally, comparing rejection of the sign even with witnesses against acceptance exactly when witnessed. -/
namespace Talmud.ShmuelsTeachingOnTheAgencySign
open Catalog

def words : List String := ["א\"ר", "יהודה", "אמר", "שמואל"]

abbrev chain := [«rav-yehudah-b-yechezkel»,«shmuel-(amora)»]
abbrev onSignAlone (_witnessed : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 2 = ["א\"ר", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["א\"ר", "יהודה", "אמר", "שמואל"]) ∧
    (chain.head? = some «rav-yehudah-b-yechezkel» ∧ chain.getLast? = some «shmuel-(amora)» ∧ chain.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 2 = ["אמר", "שמואל"]) ∧
    (onSignAlone w ≠ w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ShmuelsTeachingOnTheAgencySign
