import VerifiedTalmud.Catalog
/-! 91b:2–3. Rav Naḥman (plain Rav Naḥman, taken as Rav Naḥman bar Yaakov) tells them to ignore her: she has set her eyes on another man. The first flag marks her claim, the second that her eyes are on another; with the second set she is not credible. Rava reasons that had the man sinned he would have hidden himself; he fled instead, so the woman is permitted. The flag marks a man who hid. -/
namespace Talmud.WifeWhoBlamedTheAloeMerchants
open Catalog

def paragraph2 : List String := ["ההיא", "איתתא", "דלא", "הוה", "בדיחא", "דעתה", "בהדי", "גברא", "אמר", "לה", "האידנא", "מאי", "שנא", "אמרה", "ליה", "מעולם", "לא", "צערתן", "בדרך", "ארץ", "כי", "האידנא", "אמר", "לה", "לא", "הוה", "הדא", "מילתא", "האידנא", "אמרה", "ליה", "א\"כ", "הלין", "נכרים", "נפטויי", "דהוו", "הכא", "האידנא", "אי", "אנת", "לא", "דילמא", "חד", "מנהון", "אמר", "להו", "רב", "נחמן", "לא", "תשגיחון", "בה", "נותנת", "עיניה", "באחר", "הואי"]
def paragraph3 : List String := ["ההוא", "גברא", "דהוה", "מהרזיק", "בביתא", "הוא", "ואינתתא", "על", "אתא", "מריה", "דביתא", "פרטיה", "נואף", "להוצא", "וערק", "אמר", "רבא", "איתתא", "שריא", "אם", "איתא", "דעבד", "איסורא", "ארכוסי", "הוה", "מירכס"]

def words : List String := paragraph2 ++ paragraph3
abbrev credible (claims eyesElsewhere : Bool) : Bool := claims && !eyesElsewhere
abbrev permittedBy (p : Person) (hid : Bool) : Bool := decide (p = «rava») && !hid

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 46).take 2 = ["רב", "נחמן"]) else
  if p = «rava» then decide ((words.drop 70).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 48).take 7 = ["לא", "תשגיחון", "בה", "נותנת", "עיניה", "באחר", "הואי"]) ∧
    (credible c true = false ∧ credible c false = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 70).take 11 = ["אמר", "רבא", "איתתא", "שריא", "אם", "איתא", "דעבד", "איסורא", "ארכוסי", "הוה", "מירכס"]) ∧
    (permittedBy «rava» h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.WifeWhoBlamedTheAloeMerchants
