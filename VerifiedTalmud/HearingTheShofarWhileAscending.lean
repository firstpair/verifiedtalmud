import VerifiedTalmud.Catalog
/-! 28a:7–8. Take the blower ascending for his own fulfillment and hearing the clear sound throughout. Full hearing works even under a rule that would reject a clear beginning alone. The concern is that the head might emerge while the shofar remains below. Declining to disqualify on this possibility leaves the rule for an actual echo in place. -/
namespace Talmud.HearingTheShofarWhileAscending
open Catalog

def paragraph7 : List String := ["כי", "קאמר", "רבה", "בתוקע", "ועולה", "לנפשיה"]
def paragraph8 : List String := ["אי", "הכי", "מאי", "למימרא", "מהו", "דתימא", "זמנין", "דמפיק", "רישיה", "ואכתי", "שופר", "בבור", "וקא", "מיערבב", "קלא", "קמ\"ל"]

def words : List String := paragraph7 ++ paragraph8
def context28ap6 : List String := ["ת\"ש", "התוקע", "לתוך", "הבור", "או", "לתוך", "הדות", "או", "לתוך", "הפיטס", "אם", "קול", "שופר", "שמע", "יצא", "ואם", "קול", "הברה", "שמע", "לא", "יצא", "ואמאי", "ליפוק", "בתחילת", "תקיעה", "מקמי", "דליערבב", "קלא"]
def entire (earlyClear lateClear : Bool) := earlyClear && lateClear
def disqualify (precaution possibleMix actualMix : Bool) := actualMix || (precaution && possibleMix)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 2 = ["קאמר", "רבה"]) else
  false

theorem textualCase (first last : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 3).take 3 = ["בתוקע", "ועולה", "לנפשיה"]) ∧
    (((context28ap6.drop 10).take 11 = ["אם", "קול", "שופר", "שמע", "יצא", "ואם", "קול", "הברה", "שמע", "לא", "יצא"]) ∧ (entire true true = true ∧ (entire first last = true ↔ first = true ∧ last = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases first <;> cases last <;> decide

theorem consequence (risk echo : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 12).take 10 = ["זמנין", "דמפיק", "רישיה", "ואכתי", "שופר", "בבור", "וקא", "מיערבב", "קלא", "קמ\"ל"]) ∧
    (((context28ap6.drop 10).take 11 = ["אם", "קול", "שופר", "שמע", "יצא", "ואם", "קול", "הברה", "שמע", "לא", "יצא"]) ∧ (disqualify true risk echo ≠ disqualify false risk echo ↔ risk = true ∧ echo = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases risk <;> cases echo <;> decide

end Talmud.HearingTheShofarWhileAscending
