import VerifiedTalmud.Catalog
/-! 47a:9–10. The text gives four kav for both handfuls together. Equal hands are an assumption of the model. Two explanations are reported, one about a porridge and one about seed. Either suffices. -/
namespace Talmud.FourKavInHisHands
open Catalog

def paragraph9 : List String := ["אמרו", "עליו", "על", "רבי", "ישמעאל", "בן", "קמחית", "שהיה", "חופן", "ארבעת", "קבין", "במלוא", "חפניו", "ואומר", "כל", "הנשים", "זרדו", "וזרד", "אימא", "עלה", "לגג", "איכא", "דאמרי", "בערסן", "וכדרבה", "בר", "יונתן", "דאמר", "רבה", "בר", "יונתן", "אמר", "רבי", "יחיאל", "ערסן", "יפה", "לחולה"]
def paragraph10 : List String := ["ואיכא", "דאמרי", "בשכבת", "זרע", "וכדרבי", "אבהו", "דרבי", "אבהו", "רמי", "כתיב", "(שמואל", "ב", "כב,", "מ)", "ותזרני", "[חיל]", "למלחמה", "וכתיב", "(תהלים", "יח,", "לג)", "המאזרני", "חיל", "למלחמה", "אמר", "דוד", "לפני", "הקב\"ה", "רבש\"ע", "זריתני", "וזרזתני"]

def words : List String := paragraph9 ++ paragraph10
abbrev explained (porridge seed : Bool) := porridge || seed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-kimhit» then decide ((words.drop 4).take 3 = ["ישמעאל", "בן", "קמחית"]) else
  if p = «rabbi-abahu» then decide ((words.drop 42).take 1 = ["אבהו"]) else
  if p = «king-david» then decide ((words.drop 61).take 2 = ["אמר", "דוד"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rabbi-yishmael-b-kimhit» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 8).take 5 = ["חופן", "ארבעת", "קבין", "במלוא", "חפניו"]) ∧
    (h + h = 4 → h = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yishmael-b-kimhit» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 21).take 3 = ["איכא", "דאמרי", "בערסן"] ∧
     (words.drop 37).take 4 = ["ואיכא", "דאמרי", "בשכבת", "זרע"]) ∧
    (explained a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FourKavInHisHands
