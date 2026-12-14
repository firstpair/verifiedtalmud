import VerifiedTalmud.Catalog
/-! 105b:14–15. The first flag records her binding word and the second the sages’ releasing word. A true flag records that harmful spirits are common there. His earlier guess, waste water, is not the reason given. -/
namespace Talmud.MatronOnTheBoat
open Catalog

def paragraph14 : List String := ["רב", "חסדא", "ורבה", "בר", "רב", "הונא", "הוו", "קאזלי", "בארבא", "אמרה", "להו", "ההיא", "מטרוניתא", "אותבן", "בהדייכו", "לא", "אותבוה", "אמרה", "מלתא", "אסרתה", "לארבא", "אמרו", "אינהו", "מילתא", "שריוה", "אמרה", "להו", "מאי", "איעביד", "לכו", "דלא", "מקנח", "לכו", "בחספא", "ולא", "קטיל", "לכו", "כינה", "אמנייכו", "ולא", "אכיל", "לכו", "ירקא", "מכישא", "דאסר", "גינאה"]
def paragraph15 : List String := ["ואמר", "אביי", "מריש", "הוה", "אמינא", "האי", "דלא", "אכלי", "ירקא", "דנפל", "אתכא", "משום", "מאיסותא", "אמר", "לי", "מר", "משום", "דקשה", "לריח", "הפה", "ואמר", "אביי", "מריש", "הוה", "אמינא", "האי", "דלא", "יתבי", "תותי", "מרזיבא", "משום", "שופכים", "אמר", "לי", "מר", "משום", "דשכיחי", "מזיקין"]

def words : List String := paragraph14 ++ paragraph15
abbrev sails (bound released : Bool) := !bound || released
abbrev avoided (demonsFrequent : Bool) := demonsFrequent

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 2 = ["רב", "חסדא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 2).take 4 = ["ורבה", "בר", "רב", "הונא"]) else
  if p = «abaye» then decide ((words.drop 46).take 2 = ["ואמר", "אביי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 17).take 4 = ["אמרה", "מלתא", "אסרתה", "לארבא"]) ∧
    (sails true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 81).take 3 = ["משום", "דשכיחי", "מזיקין"]) ∧
    (avoided d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MatronOnTheBoat
