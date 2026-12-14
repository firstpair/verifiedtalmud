import VerifiedTalmud.Catalog
/-! 4b:15–16. The flags mark sight in each eye. As one comes to see with both eyes, so one comes to be seen. The first flag marks milk as the medium, the second a usual way of cooking. Cooking in fat is not the usual way, so the verse must mean milk. -/
namespace Talmud.SeeingWithBothEyes
open Catalog

def paragraph15 : List String := ["והרי", "(שמות", "כג,", "יז)", "יראה", "יראה", "דכי", "הדדי", "נינהו", "ופליגי", "דתניא", "יוחנן", "בן", "דהבאי", "אומר", "משום", "רבי", "יהודה", "בן", "תימא", "הסומא", "בא'", "מעיניו", "פטור", "מן", "הראיה", "שנא'", "יראה", "יראה", "כדרך", "שבא", "לראות", "כך", "בא", "ליראות", "מה", "לראות", "בשתי", "עיניו", "אף", "ליראות", "בשתי", "עיניו"]
def paragraph16 : List String := ["אלא", "אמר", "רב", "אחא", "בריה", "דרב", "איקא", "אמר", "קרא", "(שמות", "כג,", "יט)", "לא", "תבשל", "גדי", "דרך", "בישול", "אסרה", "תורה"]

def words : List String := paragraph15 ++ paragraph16
abbrev obligatedToAppear (leftEye rightEye : Bool) := leftEye && rightEye
abbrev prohibitedCooking (inMilk usualCooking : Bool) := inMilk && usualCooking

def inPassage (p : Person) : Bool :=
  if p = «yohanan-b-dahavai» then decide ((words.drop 11).take 3 = ["יוחנן", "בן", "דהבאי"]) else
  if p = «yehudah-b-tema» then decide ((words.drop 17).take 3 = ["יהודה", "בן", "תימא"]) else
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 45).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase (l r : Bool) :
    (inPassage «yohanan-b-dahavai» = true ∧
     inPassage «yehudah-b-tema» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 29).take 6 = ["כדרך", "שבא", "לראות", "כך", "בא", "ליראות"]) ∧
    (obligatedToAppear l r = true ↔ (l = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases r <;> decide

theorem consequence (w : Bool) :
    (inPassage «yohanan-b-dahavai» = true ∧
     inPassage «yehudah-b-tema» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 58).take 4 = ["דרך", "בישול", "אסרה", "תורה"]) ∧
    (prohibitedCooking false w = false ∧ (prohibitedCooking true w = true ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SeeingWithBothEyes
