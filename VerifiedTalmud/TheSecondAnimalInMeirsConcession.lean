import VerifiedTalmud.Catalog
/-! 23b:21. Sheshet reports Meir’s agreement with the Sages. The subject of the concession follows the verb. Read with 24a.1, which supplies the guarantee arrangement. Two were designated together. After atonement with one, the other retains its sanctity. -/
namespace Talmud.TheSecondAnimalInMeirsConcession
open Catalog

def words : List String := ["א\"ר", "ששת", "מודה", "ר\"מ", "לחכמים"]

abbrev unused126 (designated used : Nat) := designated - used

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 1 = ["ששת"]) else
  if p = «rabbi-meir» then decide ((words.drop 3).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 5 = ["א\"ר", "ששת", "מודה", "ר\"מ", "לחכמים"]) ∧
    (words[1]? = some "ששת" ∧ words[2]? = some "מודה" ∧ words[3]? = some "ר\"מ") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 3 = ["מודה", "ר\"מ", "לחכמים"]) ∧
    (unused126 2 1 = 1 ∧ (n ≤ 2 → (unused126 2 n = 1 ↔ n = 1))) := by
  refine ⟨by decide, ?_⟩
  unfold unused126
  omega

end Talmud.TheSecondAnimalInMeirsConcession
