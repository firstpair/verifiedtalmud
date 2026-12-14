import VerifiedTalmud.Catalog
/-! 66b:4. The first flag marks that the cumin gave only smell, the second that the forbidden fuel was burned up. For Rava the smell alone is nothing. There the prohibited fuel is burned, so the bread is permitted for that reason, not because smell is nothing. The bread is forbidden only if neither holds. -/
namespace Talmud.SmellIsNothing
open Catalog

def words : List String := ["אמר", "רבא", "מנא", "אמינא", "לה", "דריחא", "ולא", "כלום", "הוא", "דתנן", "תנור", "שהסיקו", "בכמון", "של", "תרומה", "ואפה", "בו", "את", "הפת", "הפת", "מותרת", "לפי", "שאין", "טעם", "כמון", "אלא", "ריחא", "כמון", "ואביי", "שאני", "התם", "דמיקלא", "איסוריה"]

abbrev breadPermitted (onlySmell prohibitionBurned : Bool) : Bool := onlySmell || prohibitionBurned

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "מנא"]) else
  if p = «abaye» then decide ((words.drop 28).take 2 = ["ואביי", "שאני"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 21).take 7 = ["לפי", "שאין", "טעם", "כמון", "אלא", "ריחא", "כמון"]) ∧
    (breadPermitted true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 29).take 4 = ["שאני", "התם", "דמיקלא", "איסוריה"]) ∧
    (breadPermitted s true = true ∧ (breadPermitted s b = false ↔ s = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.SmellIsNothing
