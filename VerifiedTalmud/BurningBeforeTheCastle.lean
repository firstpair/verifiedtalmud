import VerifiedTalmud.Catalog
/-! 82a:5–6. Not heeded. Asked. -/
namespace Talmud.BurningBeforeTheCastle
open Catalog

def paragraph5 : List String := ["ת\"ר", "באו", "לשורפו", "בחצרותיהן", "ומעצי", "המערכה", "אין", "שומעין", "להן", "לפני", "הבירה", "ומעצי", "עצמן", "אין", "שומעין", "להן"]
def paragraph6 : List String := ["בשלמא", "מעצי", "המערכה", "בחצרותיהן", "אין", "שומעין", "להן", "דילמא", "פיישן", "מינייהו", "ואתו", "בהו", "לידי", "תקלה", "אלא", "לפני", "הבירה", "מעצי", "עצמן", "מ\"ט", "לא"]

def words : List String := paragraph5 ++ paragraph6
abbrev heeded4023 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 8 = ["באו", "לשורפו", "בחצרותיהן", "ומעצי", "המערכה", "אין", "שומעין", "להן"]) ∧
    (heeded4023 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 7 = ["אלא", "לפני", "הבירה", "מעצי", "עצמן", "מ\"ט", "לא"]) ∧
    (heeded4023 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurningBeforeTheCastle
