import VerifiedTalmud.Catalog
/-! 111b:7–9. The flag says the idolaters were a multitude of a city; individuals are stoned and their property spared, a multitude dies by the sword and its property is lost. Flags: the property is inside the city, its owner is wicked; the righteous lose only what is inside, the wicked lose everything. -/
namespace Talmud.PropertyOfTheRighteousInsideTheCity
open Catalog

def paragraph7 : List String := ["זה", "חומר", "ביחידים", "מבמרובים", "שהיחידים", "בסקילה", "לפיכך", "ממונם", "פלט", "והמרובין", "בסייף", "לפיכך", "ממונם", "אבד"]
def paragraph8 : List String := ["(דברים", "יג,", "טז)", "הכה", "תכה", "את", "יושבי", "העיר", "הזאת", "לפי", "חרב", "החמרת", "והגמלת", "העוברת", "ממקום", "למקום", "הרי", "אלו", "מצילין", "אותה"]
def paragraph9 : List String := ["שנא'", "(דברים", "יג,", "טז)", "החרם", "אותה", "ואת", "כל", "אשר", "בה", "ואת", "בהמתה", "לפי", "חרב", "מכאן", "אמרו", "נכסי", "צדיקים", "שבתוכה", "אובדין", "שבחוצה", "לה", "פליטין", "ושל", "רשעים", "בין", "שבתוכה", "בין", "שבחוצה", "לה", "הרי", "אלו", "אובדין"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev propertyLost (multitude : Bool) : Bool := multitude
abbrev righteousLoses (inside wicked : Bool) : Bool := wicked || inside

theorem textualCase (a : Bool) :
    ((words.drop 4).take 10 = ["שהיחידים", "בסקילה", "לפיכך", "ממונם", "פלט", "והמרובין", "בסייף", "לפיכך", "ממונם", "אבד"]) ∧
    (propertyLost a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 50).take 7 = ["נכסי", "צדיקים", "שבתוכה", "אובדין", "שבחוצה", "לה", "פליטין"]) ∧
    (righteousLoses a b = false ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PropertyOfTheRighteousInsideTheCity
