import VerifiedTalmud.Catalog
/-! 35a:4–5. The Gemara identifies the men of Pafunya as Rav Aḥa bar Yaakov. Positive commandments bound to a time. -/
namespace Talmud.SagesOfPafunya
open Catalog

def paragraph4 : List String := ["הניחא", "למ\"ד", "שני", "כתובים", "הבאים", "כאחד", "אין", "מלמדין", "אלא", "למ\"ד", "מלמדין", "מאי", "איכא", "למימר", "אמר", "רבא", "פפונאי", "ידעי", "לה", "לטעמא", "דהא", "מילתא"]
def paragraph5 : List String := ["ומנו", "רב", "אחא", "בר", "יעקב", "אמר", "קרא", "(שמות", "יג,", "ט)", "והיה", "לך", "לאות", "על", "ידך", "ולזכרון", "בין", "עיניך", "למען", "תהיה", "תורת", "ה'", "בפיך", "הוקשה", "כל", "התורה", "כולה", "לתפילין", "מה", "תפילין", "מ\"ע", "שהזמן", "גרמא", "ונשים", "פטורות", "אף", "כל", "מ\"ע", "שהזמן", "גרמא", "נשים", "פטורות", "ומדמצות", "עשה", "שהזמן", "גרמא", "נשים", "פטורות", "מכלל", "דמ\"ע", "שלא", "הזמן", "גרמא", "נשים", "חייבות"]

def words : List String := paragraph4 ++ paragraph5
abbrev creditedBy (p : Person) : Option Person := if p = «rava» then some «rav-aha-b-yaakov» else none
abbrev womenObligated (positive timeBound : Bool) := !(positive && timeBound)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 14).take 3 = ["אמר", "רבא", "פפונאי"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 24).take 3 = ["אחא", "בר", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 16).take 6 = ["פפונאי", "ידעי", "לה", "לטעמא", "דהא", "מילתא"]) ∧
    (creditedBy «rava» = some «rav-aha-b-yaakov») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 45).take 5 = ["הוקשה", "כל", "התורה", "כולה", "לתפילין"]) ∧
    (womenObligated true t = !t ∧ womenObligated false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SagesOfPafunya
