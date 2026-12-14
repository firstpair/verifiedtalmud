import VerifiedTalmud.Catalog
/-! 54b:27–28. A true flag marks the law of Shabbat rest. Ploughing with different kinds is another matter, so a person may plough and pull with any of them. Rav Pappa reports the reason from Rav Aḥa bar Yaakov: the likeness holds for rest alone. -/
namespace Talmud.ManLikenedForRest
open Catalog

def paragraph27 : List String := ["אי", "הכי", "אפילו", "אדם", "ליתסר", "אלמה", "תנן", "אדם", "מותר", "עם", "כולן", "לחרוש", "ולמשוך"]
def paragraph28 : List String := ["אמר", "רב", "פפא", "פפונאי", "ידעי", "טעמא", "דהא", "מילתא", "ומנו", "רב", "אחא", "בר", "יעקב", "אמר", "קרא", "(דברים", "ה,", "יג)", "למען", "ינוח", "עבדך", "ואמתך", "כמוך", "להנחה", "הקשתיו", "ולא", "לדבר", "אחר:"]

def words : List String := paragraph27 ++ paragraph28
abbrev manLikened (matterIsRest : Bool) := matterIsRest

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 15).take 1 = ["פפא"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 23).take 3 = ["אחא", "בר", "יעקב"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 7).take 6 = ["אדם", "מותר", "עם", "כולן", "לחרוש", "ולמשוך"]) ∧
    (manLikened false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 36).take 4 = ["להנחה", "הקשתיו", "ולא", "לדבר"]) ∧
    (manLikened r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ManLikenedForRest
