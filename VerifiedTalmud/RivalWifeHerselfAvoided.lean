import VerifiedTalmud.Catalog
/-! 14b:11–12. School 0 is Beit Shammai, 1 Beit Hillel; the flag says the woman in question is the rival wife herself. For Beit Hillel the rival’s union carries karet and her children are mamzerim. Offspring of a union forbidden by a plain prohibition are fit, so Beit Shammai refrained only from the rival wife herself, as Rav Naḥman bar Yitzḥak says elsewhere. -/
namespace Talmud.RivalWifeHerselfAvoided
open Catalog

def paragraph11 : List String := ["אי", "אמרת", "בשלמא", "עשו", "משום", "הכי", "נמנעו", "אלא", "אי", "אמרת", "לא", "עשו", "אמאי", "נמנעו", "ותסברא", "נהי", "נמי", "דעשו", "בשלמא", "בית", "הלל", "נמנעו", "מבית", "שמאי", "דחייבי", "כריתות", "נינהו", "וממזרים", "הם", "לב\"ה"]
def paragraph12 : List String := ["אלא", "ב\"ש", "אמאי", "נמנעו", "מב\"ה", "בני", "חייבי", "לאוין", "נינהו", "וכשרים", "נינהו", "כדאמר", "רב", "נחמן", "בר", "יצחק", "לא", "נצרכה", "אלא", "לצרה", "עצמה", "ה\"נ", "לא", "נצרכה", "אלא", "לצרה", "עצמה"]

def words : List String := paragraph11 ++ paragraph12
abbrev refrains (school : Nat) (rivalHerself : Bool) : Bool := school = 1 || rivalHerself

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 41).take 5 = ["כדאמר", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 19).take 8 = ["בית", "הלל", "נמנעו", "מבית", "שמאי", "דחייבי", "כריתות", "נינהו"]) ∧
    (refrains 1 r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 46).take 5 = ["לא", "נצרכה", "אלא", "לצרה", "עצמה"]) ∧
    (refrains 0 true = true ∧ refrains 0 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RivalWifeHerselfAvoided
