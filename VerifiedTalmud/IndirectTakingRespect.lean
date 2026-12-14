import VerifiedTalmud.Catalog
/-! 42a:2–3. The flags mark taking by means of an object and a respectful manner. Direct taking is not limited by this qualification. -/
namespace Talmud.IndirectTakingRespect
open Catalog

def paragraph2 : List String := ["רבא", "אמר", "אפילו", "תימא", "שלא", "הפכו", "הב\"ע", "כגון", "שהוציאו", "בכלי", "והא", "רבא", "הוא", "דאמר", "לקיחה", "על", "ידי", "דבר", "אחר", "שמה", "לקיחה", "הני", "מילי", "דרך", "כבוד", "אבל", "דרך", "בזיון", "לא"]
def paragraph3 : List String := ["אמר", "רב", "הונא", "אומר", "היה", "רבי", "יוסי", "עולת", "העוף", "שנמצאת", "בין", "אגפיים", "וכסבור", "חטאת", "העוף", "היא", "ואכלה", "פטור", "מאי", "קא", "משמע", "לן", "דטעה", "בדבר", "מצוה", "פטור", "היינו", "הך"]

def words : List String := paragraph2 ++ paragraph3
abbrev taking (viaObject respectful : Bool) := !viaObject || respectful

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rav-huna» then decide ((words.drop 31).take 1 = ["הונא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 35).take 1 = ["יוסי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 7 = ["לקיחה", "על", "ידי", "דבר", "אחר", "שמה", "לקיחה"]) ∧
    (taking true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 21).take 8 = ["הני", "מילי", "דרך", "כבוד", "אבל", "דרך", "בזיון", "לא"]) ∧
    (taking v false = false ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.IndirectTakingRespect
