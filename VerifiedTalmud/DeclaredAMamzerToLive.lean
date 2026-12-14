import VerifiedTalmud.Catalog
/-! 78b:12–13. The flags mark being a mamzer and being publicly declared one. Following the teaching just before, an unknown mamzer does not survive, while a declared one does; so the declaration gave him life. The flags mark being a Gibeonite and David’s decree. Both are needed for the bar he attributes to David. Rav Ḥana bar Adda has no catalog entry and is not linked. -/
namespace Talmud.DeclaredAMamzerToLive
open Catalog

def paragraph12 : List String := ["ההוא", "דהוי", "בשבבותיה", "דר'", "אמי", "אכריז", "עליה", "דממזרא", "הוה", "בכי", "ואזיל", "אמר", "ליה", "חיים", "נתתי", "לך"]
def paragraph13 : List String := ["אמר", "רב", "חנא", "בר", "אדא", "נתינים", "דוד", "גזר", "עליהם", "שנאמר", "(שמואל", "ב", "כא,", "ב)", "ויקרא", "המלך", "לגבעונים", "ויאמר", "אליהם", "והגבעונים", "לא", "מבני", "ישראל", "המה", "וגו'"]

def words : List String := paragraph12 ++ paragraph13
abbrev survives (isMamzer declared : Bool) : Bool := !isMamzer || declared
abbrev barred (gibeonite davidDecreed : Bool) : Bool := gibeonite && davidDecreed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 4).take 3 = ["אמי", "אכריז", "עליה"]) else
  if p = «king-david» then decide ((words.drop 21).take 3 = ["נתינים", "דוד", "גזר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 13).take 3 = ["חיים", "נתתי", "לך"]) ∧
    (survives true d = d ∧ survives false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (g d : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 35).take 5 = ["והגבעונים", "לא", "מבני", "ישראל", "המה"]) ∧
    (barred g d = true ↔ g = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases d <;> decide

end Talmud.DeclaredAMamzerToLive
