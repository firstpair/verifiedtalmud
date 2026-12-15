import VerifiedTalmud.Catalog
/-! 52b:21–22. The flags mark Beit Shammai’s view and that the waiter is an am haaretz. Beit Hillel forbid such a waiter; Beit Shammai permit him. The flags mark this case (the waiter) and Rabbi Oshaya’s reversed version. Rabbi Yosei bar Ḥanina in the name of Rav Huna: throughout the chapter the halakha follows Beit Hillel except here; Rabbi Oshaya teaches the views reversed, so here too it follows Beit Hillel. -/
namespace Talmud.HalakhaWithBeitHillelExceptTheWaiter
open Catalog

def paragraph21 : List String := ["במאי", "קמיפלגי", "ב\"ה", "סברי", "אסור", "להשתמש", "בשמש", "ע\"ה", "וב\"ש", "סברי", "מותר", "להשתמש", "בשמש", "ע\"ה"]
def paragraph22 : List String := ["א\"ר", "יוסי", "בר", "חנינא", "א\"ר", "הונא", "בכוליה", "פרקין", "הלכה", "כב\"ה", "בר", "מהא", "דהלכה", "כב\"ש", "ור'", "אושעיא", "מתני", "איפכא", "ובהא", "נמי", "הלכה", "כב\"ה:"]

def words : List String := paragraph21 ++ paragraph22
abbrev permitsAmHaaretz (shammai amHaaretz : Bool) : Bool := shammai || !amHaaretz
abbrev halakhaHillel (thisCase oshayaVersion : Bool) : Bool := !thisCase || oshayaVersion

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 15).take 3 = ["יוסי", "בר", "חנינא"]) else
  if p = «rav-huna» then decide ((words.drop 19).take 1 = ["הונא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 29).take 1 = ["אושעיא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 8).take 6 = ["וב\"ש", "סברי", "מותר", "להשתמש", "בשמש", "ע\"ה"]) ∧
    (permitsAmHaaretz s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c o : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 20).take 8 = ["בכוליה", "פרקין", "הלכה", "כב\"ה", "בר", "מהא", "דהלכה", "כב\"ש"]) ∧
    (halakhaHillel c o = false ↔ c = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases o <;> decide

end Talmud.HalakhaWithBeitHillelExceptTheWaiter
