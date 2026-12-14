import VerifiedTalmud.Catalog
/-! 20b:14–16. A true flag marks the rabbinic decree made on account of a second act. A true flag means both can be kept, as here through ḥalitza. The retraction is attributed to Rava or to Rav Ashi. -/
namespace Talmud.FirstAndSecondIntercourse
open Catalog

def paragraph14 : List String := ["אלא", "אמר", "רבא", "גזרה", "ביאה", "ראשונה", "אטו", "ביאה", "שניה"]
def paragraph15 : List String := ["תניא", "נמי", "הכי", "אם", "בעלו", "קנו", "בביאה", "ראשונה", "ואסור", "לקיימן", "בביאה", "שניה"]
def paragraph16 : List String := ["הדר", "אמר", "רבא", "ואיתימא", "רב", "אשי", "לאו", "מילתא", "היא", "דאמרי", "דאמר", "ריש", "לקיש", "כל", "מקום", "שאתה", "מוצא", "עשה", "ולא", "תעשה", "אם", "אתה", "יכול", "לקיים", "שניהם", "מוטב", "ואם", "לאו", "יבא", "עשה", "וידחה", "את", "לא", "תעשה", "הכא", "נמי", "אפשר", "בחליצה", "דמקיים", "עשה", "ולא", "תעשה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev firstAllowed (decree : Bool) := !decree
abbrev overrides (bothPossible : Bool) := !bothPossible

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אלא", "אמר", "רבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 31).take 3 = ["דאמר", "ריש", "לקיש"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 6 = ["גזרה", "ביאה", "ראשונה", "אטו", "ביאה", "שניה"]) ∧
    (firstAllowed d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 41).take 14 = ["אם", "אתה", "יכול", "לקיים", "שניהם", "מוטב", "ואם", "לאו", "יבא", "עשה", "וידחה", "את", "לא", "תעשה"]) ∧
    (overrides b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FirstAndSecondIntercourse
