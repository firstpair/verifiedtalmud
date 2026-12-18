import VerifiedTalmud.Catalog
/-! 7b:1. The aligned first sentence concludes Rabbi Yehoshua ben Hananya’s reply from 7a:18. A different explanation follows. It makes distraction necessary for loss without making it sufficient. The comparison pairs spoiling of the three liquids with forgetting Torah. Use one attention condition to test the common logical form. -/
namespace Talmud.TheSecondComparisonWithThreeLiquids
open Catalog

def words : List String := ["אי", "הוו", "סנו", "טפי", "הוו", "גמירי", "דבר", "אחר", "מה", "שלשה", "משקין", "הללו", "אין", "נפסלין", "אלא", "בהיסח", "הדעת", "אף", "דברי", "תורה", "אין", "משתכחין", "אלא", "בהיסח", "הדעת"]

def context7ap18 : List String := ["אזלה", "ואמרה", "ליה", "לאבוה", "רמייא", "לחמרא", "במני", "דהבא", "וכספא", "ותקיף", "אתו", "ואמרו", "ליה", "אמר", "לה", "לברתיה", "מאן", "אמר", "לך", "הכי", "אמרה", "ליה", "רבי", "יהושע", "בן", "חנניה", "קריוהו", "אמר", "ליה", "אמאי", "אמרת", "לה", "הכי", "אמר", "ליה", "כי", "היכי", "דאמרה", "לי", "אמרי", "לה", "והא", "איכא", "שפירי", "דגמירי"]
abbrev guarded1745 (loss distracted : Bool) := !loss || distracted
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context7ap18.drop 22).take 4 = ["רבי", "יהושע", "בן", "חנניה"]) else
  false

theorem textualCase (lost : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 6 = ["אי", "הוו", "סנו", "טפי", "הוו", "גמירי"] ∧
     (words.drop 6).take 2 = ["דבר", "אחר"]) ∧
    (guarded1745 lost true = true) := by
  refine ⟨by decide, ?_⟩
  cases lost <;> decide

theorem consequence (spoilt forgotten : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 12).take 5 = ["אין", "נפסלין", "אלא", "בהיסח", "הדעת"] ∧
     (words.drop 20).take 5 = ["אין", "משתכחין", "אלא", "בהיסח", "הדעת"]) ∧
    ((guarded1745 spoilt false && guarded1745 forgotten false) = true ↔ spoilt = false ∧ forgotten = false) := by
  refine ⟨by decide, ?_⟩
  cases spoilt <;> cases forgotten <;> decide

end Talmud.TheSecondComparisonWithThreeLiquids
