import VerifiedTalmud.Catalog
/-! 25a:7–8. Kind 0 is human excrement, forbidden in every case; kind 1 is that of pigs or dogs. The flag marks hides placed in it. The first flag marks the recitation of Shema rather than words of Torah; the second marks one’s own odor rather than another’s. His answer permits only Torah study and only near another’s odor. -/
namespace Talmud.FoulOdorWithoutSource
open Catalog

def paragraph7 : List String := ["אמר", "רבא", "לית", "הלכתא", "כי", "הא", "מתניתא", "(בכל", "הני", "שמעתתא)", "אלא", "כי", "הא", "דתניא", "לא", "יקרא", "אדם", "ק\"ש", "לא", "כנגד", "צואת", "אדם", "ולא", "כנגד", "צואת", "חזירים", "ולא", "כנגד", "צואת", "כלבים", "בזמן", "שנתן", "עורות", "לתוכן"]
def paragraph8 : List String := ["בעו", "מיניה", "מרב", "ששת", "ריח", "רע", "שאין", "לו", "עיקר", "מהו", "אמר", "להו", "אתו", "חזו", "הני", "ציפי", "דבי", "רב", "דהני", "גנו", "והני", "גרסי", "וה\"מ", "בדברי", "תורה", "אבל", "בק\"ש", "לא", "ודברי", "תורה", "נמי", "לא", "אמרן", "אלא", "דחבריה", "אבל", "דידיה", "לא:"]

def words : List String := paragraph7 ++ paragraph8
abbrev forbiddenOpposite (kind : Nat) (hidesInside : Bool) : Bool := kind = 0 || hidesInside
abbrev permittedNear (shema own : Bool) : Bool := !shema && !own

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-sheshet» then decide ((words.drop 37).take 1 = ["ששת"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 22).take 12 = ["ולא", "כנגד", "צואת", "חזירים", "ולא", "כנגד", "צואת", "כלבים", "בזמן", "שנתן", "עורות", "לתוכן"]) ∧
    (forbiddenOpposite 1 h = h ∧ forbiddenOpposite 0 h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 38).take 6 = ["ריח", "רע", "שאין", "לו", "עיקר", "מהו"] ∧
     (words.drop 67).take 5 = ["אלא", "דחבריה", "אבל", "דידיה", "לא:"]) ∧
    (permittedNear s o = true ↔ s = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.FoulOdorWithoutSource
