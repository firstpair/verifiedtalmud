import VerifiedTalmud.Catalog
/-! 69a:19–21. The first flag marks a woman who says she saw blood, the second that she saw at twilight. One who saw by day immerses nine times and at twilight eleven; the baraita gives fifteen for one who saw nothing. The woman who says she saw nothing would need more immersions than one who saw, which inverts the expected order. -/
namespace Talmud.FifteenImmersionsAbsurd
open Catalog

def paragraph19 : List String := ["לא", "ראיתי", "כל", "עיקר", "מטבילין", "אותה", "ט\"ו", "טבילות", "אמר", "רבא", "האי", "דינא", "דלא", "דינא", "דייני", "בגלחי", "דאית", "ליה", "תורא", "לירעי", "חד", "יומא", "דלית", "ליה", "תורא", "לירעי", "תרי", "יומי"]
def paragraph20 : List String := ["אתרמי", "להו", "יתמא", "בר", "ארמלתא", "יהבי", "ליה", "תורי", "אזל", "נכסינהו", "אמר", "להו", "דאית", "ליה", "תורא", "לשקול", "חד", "משכא", "דלית", "ליה", "תורא", "לשקול", "תרי", "משכי", "אמרי", "ליה", "מאי", "האי", "דקאמרת", "אמר", "להו", "סוף", "דינא", "כתחלת", "דינא", "תחלת", "דינא", "לאו", "מאן", "דלית", "ליה", "עדיף", "סוף", "דינא", "נמי", "מאן", "דלית", "ליה", "עדיף"]
def paragraph21 : List String := ["הכא", "נמי", "ומה", "היכא", "דאמרה", "ראיתי", "סגי", "לה", "אי", "בתשע", "טבילות", "אי", "בי\"א", "טבילות", "היכא", "דקאמרה", "איהי", "לא", "ראיתי", "בעיא", "חמש", "עשרה", "טבילות"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev immersions (saw atTwilight : Bool) : Nat := if !saw then 15 else if atTwilight then 11 else 9

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 3 = ["אמר", "רבא", "האי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["לא", "ראיתי", "כל", "עיקר", "מטבילין", "אותה"]) ∧
    (immersions false t = 15) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t u : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 91).take 9 = ["היכא", "דקאמרה", "איהי", "לא", "ראיתי", "בעיא", "חמש", "עשרה", "טבילות"]) ∧
    (immersions true t < immersions false u) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases u <;> decide

end Talmud.FifteenImmersionsAbsurd
