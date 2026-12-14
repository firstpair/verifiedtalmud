import VerifiedTalmud.Catalog
/-! 9a:1–2. The flags mark a real assent to betrothal and a reply that only echoes the request. Rav Ḥama rules that “give, give” is nothing. The same: an echo of the request is no assent, so only a real assent betroths. -/
namespace Talmud.GiveGivePourPour
open Catalog

def paragraph1 : List String := ["חומרי", "פתכייתא", "אתאי", "ההיא", "איתתא", "אמרה", "ליה", "הב", "לי", "חד", "שוכא", "אמר", "לה", "אי", "יהבינא", "ליך", "מיקדשת", "לי", "אמרה", "ליה", "הבה", "מיהבה", "אמר", "רב", "חמא", "כל", "הבה", "מיהבה", "לאו", "כלום", "הוא"]
def paragraph2 : List String := ["ההוא", "גברא", "דהוה", "קא", "שתי", "חמרא", "בחנותא", "אתאי", "ההיא", "איתתא", "אמרה", "ליה", "הב", "לי", "חד", "כסא", "אמר", "לה", "אי", "יהיבנא", "ליך", "מיקדשת", "לי", "אמרה", "ליה", "אשקויי", "אשקיין", "אמר", "רב", "חמא", "כל", "אשקויי", "אשקיין", "לאו", "כלום", "הוא"]

def words : List String := paragraph1 ++ paragraph2
abbrev betrothed (assent mereEcho : Bool) : Bool := assent && !mereEcho

def inPassage (p : Person) : Bool :=
  if p = «rav-hama» then decide ((words.drop 22).take 3 = ["אמר", "רב", "חמא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-hama» = true ∧
     (words.drop 20).take 5 = ["הבה", "מיהבה", "אמר", "רב", "חמא"]) ∧
    (betrothed a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-hama» = true ∧
     (words.drop 61).take 6 = ["כל", "אשקויי", "אשקיין", "לאו", "כלום", "הוא"]) ∧
    (betrothed true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.GiveGivePourPour
