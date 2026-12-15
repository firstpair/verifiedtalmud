import VerifiedTalmud.Catalog
/-! 81a:4. Fix a purchase of two trees in another’s field. The coordinates represent bringing and reciting. True selects Rabbi Meir and false the anonymous ruling. -/
namespace Talmud.RecitationForTwoPurchasedTrees
open Catalog

def words : List String := ["גמ׳", "תנן", "התם", "הקונה", "שני", "אילנות", "בתוך", "של", "חבירו", "מביא", "ואינו", "קורא", "ר\"מ", "אומר", "מביא", "וקורא"]

abbrev firstFruits (meir : Bool) := (true, meir)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 12).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 9 = ["הקונה", "שני", "אילנות", "בתוך", "של", "חבירו", "מביא", "ואינו", "קורא"] ∧
     (words.drop 12).take 4 = ["ר\"מ", "אומר", "מביא", "וקורא"]) ∧
    ((firstFruits m).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 3 = ["מביא", "ואינו", "קורא"] ∧
     (words.drop 12).take 4 = ["ר\"מ", "אומר", "מביא", "וקורא"]) ∧
    ((firstFruits m).1 = (firstFruits m).2 ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RecitationForTwoPurchasedTrees
