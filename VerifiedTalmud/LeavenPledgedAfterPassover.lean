import VerifiedTalmud.Catalog
/-! 31a:10–11. The first flag marks a gentile lending to a Jew, the second the view given in Rabbi Meir’s name. When the Jew lent, the first tanna says he does not transgress and Rabbi Meir’s name says he does. The latter clause: when the gentile lent to the Jew on the security of his leaven, all agree the Jew transgresses. -/
namespace Talmud.LeavenPledgedAfterPassover
open Catalog

def paragraph10 : List String := ["לימא", "כתנאי", "ישראל", "שהלוה", "לנכרי", "על", "חמצו", "לאחר", "הפסח", "אינו", "עובר", "משום", "רבי", "מאיר", "אמרו", "עובר", "מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "למפרע", "הוא", "גובה", "ומר", "סבר", "מכאן", "ולהבא", "הוא", "גובה"]
def paragraph11 : List String := ["ותסברא", "אימא", "סיפא", "אבל", "נכרי", "שהלוה", "לישראל", "על", "חמצו", "לאחר", "הפסח", "דברי", "הכל", "עובר", "והא", "איפכא", "מיבעי", "ליה", "למאן", "דאמר", "התם", "אינו", "עובר", "הכא", "עובר", "למאן", "דאמר", "התם", "עובר", "הכא", "אינו", "עובר"]

def words : List String := paragraph10 ++ paragraph11
abbrev transgresses (gentileLent meirView : Bool) : Bool := gentileLent || meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 12).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 7 = ["אינו", "עובר", "משום", "רבי", "מאיר", "אמרו", "עובר"]) ∧
    (transgresses false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 42).take 3 = ["דברי", "הכל", "עובר"]) ∧
    (transgresses true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.LeavenPledgedAfterPassover
