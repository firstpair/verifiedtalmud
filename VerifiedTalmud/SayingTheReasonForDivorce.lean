import VerifiedTalmud.Catalog
/-! 46a:1–2. If he tells her he divorces her for a vow or reputation, he could harm her later; the first flag marks that reason. So that Jewish women not be lax about sexual matters and vows; either reason requires him to state it. Plain Rav Naḥman is taken as Rav Naḥman bar Yaakov. -/
namespace Talmud.SayingTheReasonForDivorce
open Catalog

def paragraph1 : List String := ["משום", "נדר", "אני", "מוציאך", "קסבר", "טעמא", "מאי", "משום", "קלקולא", "אי", "אמר", "לה", "הכי", "מצי", "מקלקל", "לה", "ואי", "לא", "לא", "מצי", "מקלקל", "לה"]
def paragraph2 : List String := ["איכא", "דאמרי", "אמר", "רב", "יוסף", "בר", "מניומי", "אמר", "רב", "נחמן", "צריך", "שיאמר", "לה", "הוי", "יודעת", "שמשום", "שם", "רע", "אני", "מוציאך", "ומשום", "נדר", "אני", "מוציאך", "קסבר", "טעמא", "מאי", "כדי", "שלא", "יהו", "בנות", "ישראל", "פרוצות", "בעריות", "ובנדרים", "הלכך", "צריך", "למימר", "לה", "הכי"]

def words : List String := paragraph1 ++ paragraph2
abbrev mustSay (harmReason modestyReason : Bool) : Bool := harmReason || modestyReason

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-bar-minyumi» then decide ((words.drop 25).take 4 = ["רב", "יוסף", "בר", "מניומי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 30).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 9).take 7 = ["אי", "אמר", "לה", "הכי", "מצי", "מקלקל", "לה"]) ∧
    (mustSay true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 49).take 8 = ["כדי", "שלא", "יהו", "בנות", "ישראל", "פרוצות", "בעריות", "ובנדרים"]) ∧
    (mustSay h true = true ∧ mustSay false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.SayingTheReasonForDivorce
