import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 43a:13–14. The first flag marks a base that is itself fit for use, as bricks left over from building are fit to recline on; the second marks honey in a beehive. The explanation that the hive holds honey works in summer; in the rainy season neither flag holds. -/
namespace Talmud.MatsOverBricksAndTheHive
open Catalog

def paragraph13 : List String := ["ת\"ש", "פורסין", "מחצלות", "על", "גבי", "לבנים", "בשבת", "דאישתיור", "מבנינא", "דחזיין", "למיזגא", "עלייהו"]
def paragraph14 : List String := ["ת\"ש", "פורסין", "מחצלת", "על", "גבי", "כוורת", "דבורים", "בשבת", "בחמה", "מפני", "החמה", "ובגשמים", "מפני", "הגשמים", "ובלבד", "שלא", "יתכוין", "לצוד", "הכא", "במאי", "עסקינן", "דאיכא", "דבש", "א\"ל", "רב", "עוקבא", "ממישן", "לרב", "אשי", "תינח", "בימות", "החמה"]

def words : List String := paragraph13 ++ paragraph14
abbrev matPermitted (baseFitForUse honeyInside : Bool) := baseFitForUse || honeyInside

def inPassage (p : Person) : Bool :=
  if p = «rav-ukva-of-meishan» then decide ((words.drop 37).take 2 = ["עוקבא", "ממישן"]) else
  if p = «rav-ashi» then decide ((words.drop 40).take 1 = ["אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ukva-of-meishan» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 7).take 5 = ["דאישתיור", "מבנינא", "דחזיין", "למיזגא", "עלייהו"]) ∧
    (matPermitted true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ukva-of-meishan» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 41).take 3 = ["תינח", "בימות", "החמה"]) ∧
    (matPermitted false true = true ∧ matPermitted false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MatsOverBricksAndTheHive
