import VerifiedTalmud.Catalog
/-! 32a:11–12. First flag: he used a descriptive form (“it is void”); second: he spoke after the gift reached him. After receipt only a descriptive statement takes effect. First flag: the husband said batel; second: he said it before the bill reached her. Then the bill of divorce is void, as the mishna rules. -/
namespace Talmud.BatelOrLetItBeVoid
open Catalog

def paragraph11 : List String := ["למימרא", "דבטל", "לישנא", "דלבטיל", "משמע", "והאמר", "רבה", "בר", "איבו", "אמר", "רב", "ששת", "ואמרי", "לה", "אמר", "רבה", "בר", "אבוה", "מקבל", "מתנה", "שאמר", "לאחר", "שבאתה", "מתנה", "לידו", "מתנה", "זו", "מבוטלת", "תיבטל", "אי", "איפשי", "בה", "לא", "אמר", "כלום", "בטלה", "היא", "אינה", "מתנה", "דבריו", "קיימין", "אלמא", "בטל", "מעיקרא", "משמע"]
def paragraph12 : List String := ["אמר", "אביי", "בטל"]

def words : List String := paragraph11 ++ paragraph12
abbrev giftVoided (descriptive afterReceipt : Bool) : Bool := descriptive || !afterReceipt
abbrev batelVoids (saidBatel beforeArrival : Bool) : Bool := saidBatel && beforeArrival

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 10).take 2 = ["רב", "ששת"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 15).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «abaye» then decide ((words.drop 46).take 1 = ["אביי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 35).take 6 = ["בטלה", "היא", "אינה", "מתנה", "דבריו", "קיימין"]) ∧
    (giftVoided true r = true ∧ giftVoided false true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 45).take 3 = ["אמר", "אביי", "בטל"]) ∧
    (batelVoids true true = true ∧ batelVoids b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BatelOrLetItBeVoid
