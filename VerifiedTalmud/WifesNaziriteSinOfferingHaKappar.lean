import VerifiedTalmud.Catalog
/-! 22a:2–4. The first flag says annulment uproots the vow entirely; the second selects Rabbi Elazar HaKappar’s view. The baraita has her bring the bird sin offering but not the bird burnt offering, and the Gemara assigns it to Rabbi Elazar HaKappar. For Rabbi Elazar HaKappar the nazirite is called a sinner for denying himself wine, so the sin offering is owed even when the vow is uprooted; otherwise it would fall away too. -/
namespace Talmud.WifesNaziriteSinOfferingHaKappar
open Catalog

def paragraph2 : List String := ["ת\"ש", "האשה", "שנדרה", "בנזיר", "ונטמאת", "ואח\"כ", "הפר", "לה", "בעלה", "מביאה", "חטאת", "העוף", "ואינה", "מביאה", "עולת", "העוף", "ואי", "ס\"ד", "בעל", "מיגז", "גייז", "תייתי", "נמי", "עולת", "העוף"]
def paragraph3 : List String := ["ואלא", "מאי", "מיעקר", "עקר", "חטאת", "העוף", "נמי", "לא", "תייתי", "הכי", "נמי", "והא", "מני", "ר'", "אלעזר", "הקפר", "היא"]
def paragraph4 : List String := ["דתניא", "ר\"א", "הקפר", "(בר", "רבי)", "אומר", "מה", "ת\"ל", "(במדבר", "ו,", "יא)", "מאשר", "חטא", "על", "הנפש", "וכי", "באיזו", "נפש", "חטא", "זה", "אלא", "מפני", "שציער", "עצמו", "מן", "היין", "נקרא", "חוטא", "והלא", "דברים", "ק\"ו", "ומה", "זה", "שלא", "ציער", "עצמו", "אלא", "מן", "היין", "נקרא", "חוטא", "המצער", "עצמו", "מכל", "דבר", "על", "אחת", "כמה", "וכמה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev bringsBirdSinOffering (husbandUproots kapparView : Bool) : Bool := !husbandUproots || kapparView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-hakappar» then decide ((words.drop 43).take 2 = ["ר\"א", "הקפר"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-elazar-hakappar» = true ∧
     (words.drop 9).take 7 = ["מביאה", "חטאת", "העוף", "ואינה", "מביאה", "עולת", "העוף"]) ∧
    (bringsBirdSinOffering u true = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-elazar-hakappar» = true ∧
     (words.drop 63).take 7 = ["מפני", "שציער", "עצמו", "מן", "היין", "נקרא", "חוטא"]) ∧
    (bringsBirdSinOffering true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.WifesNaziriteSinOfferingHaKappar
