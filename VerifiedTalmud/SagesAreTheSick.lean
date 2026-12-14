import VerifiedTalmud.Catalog
/-! 49a:10. The flags record whether the person is a Torah scholar and whether he is actually ill. Rava reads “the sick” as the Sages, weakened by their study, so a scholar counts even when not ill. The same definition. Rava is said to follow his own line of reasoning, so his reading applies to every scholar whether or not ill, and to the ill whether or not scholars. -/
namespace Talmud.SagesAreTheSick
open Catalog

def words : List String := ["רבא", "אמר", "מאן", "חולין", "רבנן", "רבא", "לטעמיה", "דאמר", "רבא"]

abbrev countsAsSick (sage ill : Bool) := sage || ill

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (s i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["רבא", "אמר", "מאן", "חולין", "רבנן"]) ∧
    (countsAsSick true i = true ∧ (countsAsSick s i = false ↔ s = false ∧ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem consequence (s i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 4 = ["רבא", "לטעמיה", "דאמר", "רבא"]) ∧
    (countsAsSick s true = true ∧ countsAsSick true i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.SagesAreTheSick
