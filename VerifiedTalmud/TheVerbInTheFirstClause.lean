import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 29a:15. Rav Kahana’s answer lets the immediately preceding animal clause supply the verb. If the bird is sacred, this borrowing is necessary within his explanation. In the opening there is no such antecedent. If the whole sacred class is in view it includes the bird burnt-offering requiring two. A uniform one-sign test therefore agrees with the verb test in the opening. A separate distributive reading of the latter clause remains available. -/
namespace Talmud.TheVerbInTheFirstClause
open Catalog

def words : List String := ["אלא", "מאי", "סיפא", "בקדשים", "שחיטתו", "כשרה", "מליקתו", "כשרה", "מיבעי", "ליה", "הא", "ל\"ק", "איידי", "דסליק", "מבהמה", "תנא", "נמי", "שחיטתו", "כשרה", "אלא", "רישא", "מכדי", "על", "עוף", "קאי", "אי", "ס\"ד", "בקדשים", "המולק", "מיבעי", "ליה"]
def context29ap14 : List String := ["אמר", "רב", "כהנא", "מיסתברא", "רישא", "בחולין", "וסיפא", "בקדשים", "ממאי", "מדקתני", "השוחט", "ואי", "סלקא", "דעתך", "רישא", "בקדשים", "המולק", "מיבעי", "ליה"]
def context29ap16 : List String := ["רב", "שימי", "בר", "אשי", "אמר", "רישא", "בחולין", "מהכא", "דקתני", "אחד", "בעוף", "ואי", "ס\"ד", "בקדשים", "הא", "איכא", "עולת", "העוף", "דבעי", "שני", "סימנים"]
def context29ap17 : List String := ["אלא", "מאי", "סיפא", "בקדשים", "רוב", "אחד", "בעוף", "הא", "איכא", "עולת", "העוף", "דבעי", "שני", "סימנין", "מאי", "רוב", "אחד", "רוב", "כל", "אחד", "ואחד", "ובדין", "הוא", "דליתני", "רוב", "שנים", "כיון", "דאיכא", "חטאת", "דסגי", "ליה", "בחד", "סימן", "מש\"ה", "לא", "פסיקא", "ליה"]


def wording (sacred borrowed : Bool) := !sacred || borrowed
def everyBird (includesBurnt : Bool) := !includesBurnt

def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((context29ap14.drop 1).take 2 = ["רב", "כהנא"]) else
  if p = «rav-shimi-b-ashi» then decide ((context29ap16.drop 0).take 4 = ["רב", "שימי", "בר", "אשי"]) else
  false

theorem borrowing (sacred : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     (words.drop 12).take 7 = ["איידי", "דסליק", "מבהמה", "תנא", "נמי", "שחיטתו", "כשרה"]) ∧
    ((wording sacred true ≠ wording sacred false ↔ sacred = true) ∧ (wording sacred false = true ↔ sacred = false)) := by
  refine ⟨by decide, ?_⟩
  cases sacred <;> decide

theorem secondReason (sacred : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (context29ap17.drop 14).take 7 = ["מאי", "רוב", "אחד", "רוב", "כל", "אחד", "ואחד"] ∧
     (words.drop 19).take 12 = ["אלא", "רישא", "מכדי", "על", "עוף", "קאי", "אי", "ס\"ד", "בקדשים", "המולק", "מיבעי", "ליה"]) ∧
    (wording sacred false = everyBird sacred ∧ (wording sacred true ≠ everyBird sacred ↔ sacred = true)) := by
  refine ⟨by decide, ?_⟩
  cases sacred <;> decide

end Talmud.TheVerbInTheFirstClause
