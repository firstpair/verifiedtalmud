import VerifiedTalmud.Catalog
/-! 107b:23. The first flag says the first consecration sanctified the Temple for its time, the second that it also sanctified it for the future. Ravina suggests both hold, so the place is holy now. Ravina, speaking to Rav Ashi, is taken as ravina-(i); this identification is assumed. The first flag says the sanctity holds forever, the second that the curtains serve privacy. If the place is holy anyway, the curtains are needed only for privacy. -/
namespace Talmud.RavinaOnTheFirstSanctification
open Catalog

def words : List String := ["א\"ל", "רבינא", "לרב", "אשי", "ממאי", "דלמא", "דכולי", "עלמא", "קדושה", "ראשונה", "קידשה", "לשעתה", "וקידשה", "לעתיד", "לבא", "ומר", "מאי", "דשמיע", "ליה", "קאמר", "ומר", "מאי", "דשמיע", "ליה", "קאמר", "וכי", "תימא", "קלעים", "לר'", "אליעזר", "למה", "לי", "לצניעותא", "בעלמא"]

abbrev holyNow (forItsTime forFuture : Bool) : Bool := forItsTime && forFuture
abbrev curtainsNeeded (sanctityForever modesty : Bool) : Bool := !sanctityForever || modesty

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 8).take 7 = ["קדושה", "ראשונה", "קידשה", "לשעתה", "וקידשה", "לעתיד", "לבא"]) ∧
    (holyNow true f = f ∧ holyNow false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 32).take 2 = ["לצניעותא", "בעלמא"]) ∧
    (curtainsNeeded true m = m ∧ curtainsNeeded false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RavinaOnTheFirstSanctification
