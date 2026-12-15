import VerifiedTalmud.Catalog
/-! 58a:14–15. The benefit of choosing which priest gets the gifts has no monetary value. Rabbi Abba objected from betrothal with terumot even by an Israelite. The flags mark discretion alone and outright ownership. The Israelite inherited untithed produce from his maternal grandfather, a priest, and gifts not yet separated count as separated, so he owns them outright. -/
namespace Talmud.BenefitOfDiscretionIsNotMoney
open Catalog

def paragraph14 : List String := ["גמ׳", "אמר", "עולא", "טובת", "הנאה", "אינה", "ממון", "איתיביה", "רבי", "אבא", "לעולא", "המקדש", "בתרומות", "ובמעשרות", "ובמתנות", "במי", "חטאת", "ובאפר", "פרה", "הרי", "זו", "מקודשת", "ואפילו", "ישראל"]
def paragraph15 : List String := ["א\"ל", "הכא", "בישראל", "שנפלו", "לו", "טבלים", "מבית", "אבי", "אמו", "כהן", "וקא", "סבר", "מתנות", "שלא", "הורמו", "כמי", "שהורמו", "דמיין"]

def words : List String := paragraph14 ++ paragraph15
abbrev isMoney (discretionOnly ownedOutright : Bool) : Bool := ownedOutright && !discretionOnly

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-abba» then decide ((words.drop 8).take 2 = ["רבי", "אבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 3).take 4 = ["טובת", "הנאה", "אינה", "ממון"]) ∧
    (isMoney true o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (d : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 27).take 7 = ["שנפלו", "לו", "טבלים", "מבית", "אבי", "אמו", "כהן"]) ∧
    (isMoney false true = true ∧ isMoney d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BenefitOfDiscretionIsNotMoney
