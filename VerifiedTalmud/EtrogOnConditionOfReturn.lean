import VerifiedTalmud.Catalog
/-! 137b:5–6. A true flag means he returned it as stipulated. The flags record that the gift was limited to his lifetime and that a time after his death is in question. -/
namespace Talmud.EtrogOnConditionOfReturn
open Catalog

def paragraph5 : List String := ["אמר", "רבא", "אתרוג", "זה", "נתון", "לך", "במתנה", "ע\"מ", "שתחזירהו", "לי", "נטלו", "ויצא", "בו", "החזירו", "יצא", "לא", "החזירו", "לא", "יצא", "קא", "משמע", "לן", "דמתנה", "על", "מנת", "להחזיר", "שמה", "מתנה"]
def paragraph6 : List String := ["ההיא", "איתתא", "דהוה", "לה", "דיקלא", "בארעא", "דרב", "ביבי", "בר", "אביי", "כל", "אימת", "דהות", "אזלא", "למיגזריה", "הוה", "קפיד", "עילוה", "אקניתיה", "ניהליה", "כל", "שני", "חייו", "אזל", "איהו", "אקנייה", "ניהליה", "לבנו", "קטן"]

def words : List String := paragraph5 ++ paragraph6
abbrev fulfilled (returned : Bool) := returned

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "אתרוג"]) else
  if p = «rav-bivi-b-abaye» then decide ((words.drop 35).take 3 = ["ביבי", "בר", "אביי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 13).take 6 = ["החזירו", "יצא", "לא", "החזירו", "לא", "יצא"]) ∧
    (fulfilled r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (lifetime after : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 46).take 5 = ["אקניתיה", "ניהליה", "כל", "שני", "חייו"]) ∧
    ((lifetime = true ∧ after = true) → (lifetime && !after) = false) := by
  refine ⟨by decide, ?_⟩
  cases lifetime <;> cases after <;> decide

end Talmud.EtrogOnConditionOfReturn
