import VerifiedTalmud.Catalog
/-! 24a:15–16. Whoever seizes it acquires it; the second flag marks seizing. Words that reject the gift now take effect; words that only describe it as void do not. -/
namespace Talmud.RefusingAGiftBeforeOrAfter
open Catalog

def paragraph15 : List String := ["אמר", "ר\"ל", "הנותן", "מתנה", "לחבירו", "ואמר", "הלה", "אי", "אפשי", "בה", "כל", "המחזיק", "בה", "זכה", "בה"]
def paragraph16 : List String := ["ומ\"ש", "מהא", "דאמר", "רבה", "בר", "אבוה", "אמר", "רב", "ששת", "ואמרי", "לה", "א\"ר", "אבהו", "אמר", "רב", "ששת", "מקבל", "מתנה", "שאמר", "לאחר", "שבאת", "מתנה", "לידו", "מתנה", "זו", "תיבטל", "מבוטלת", "אי", "אפשי", "בה", "דבריו", "קיימין", "בטילה", "אינה", "מתנה", "לא", "אמר", "כלום"]

def words : List String := paragraph15 ++ paragraph16
abbrev ownerless (refused seized : Bool) := refused && seized
abbrev refusalEffective (afterReceipt rejectingWords : Bool) := afterReceipt && rejectingWords

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ר\"ל", "הנותן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 18).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav-sheshet» then decide ((words.drop 22).take 3 = ["רב", "ששת", "ואמרי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 27).take 4 = ["אבהו", "אמר", "רב", "ששת"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 10).take 5 = ["כל", "המחזיק", "בה", "זכה", "בה"]) ∧
    (ownerless true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 38).take 9 = ["מתנה", "זו", "תיבטל", "מבוטלת", "אי", "אפשי", "בה", "דבריו", "קיימין"]) ∧
    (refusalEffective true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RefusingAGiftBeforeOrAfter
