import VerifiedTalmud.Catalog
/-! 68a:12–14. The flags mark a limb brought back before the mother was slaughtered and the place of the cut. If “brought back” in the first clause is precise, a returned limb is permitted wherever it is cut. The mishna is needed only for the place of the cut: that part is permitted only if the limb was brought back; elsewhere the fetus is permitted regardless. -/
namespace Talmud.ForelegReturnedAndTheCutSite
open Catalog

def paragraph12 : List String := ["אי", "אמרת", "בשלמא", "החזירו", "דרישא", "דוקא", "תנא", "סיפא", "אטו", "רישא"]
def paragraph13 : List String := ["אלא", "אי", "אמרת", "לא", "דרישא", "דוקא", "ולא", "דסיפא", "דוקא", "למה", "ליה", "למתנייה", "כלל"]
def paragraph14 : List String := ["לא", "לעולם", "אעובר", "וכדאמר", "רב", "נחמן", "בר", "יצחק", "לא", "נצרכה", "אלא", "למקום", "חתך", "הכא", "נמי", "לא", "נצרכה", "אלא", "למקום", "חתך"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev partPermitted (returnedBeforeSlaughter isCutSite : Bool) : Bool := !isCutSite || returnedBeforeSlaughter

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 26).take 5 = ["וכדאמר", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 3).take 3 = ["החזירו", "דרישא", "דוקא"]) ∧
    (partPermitted true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 31).take 5 = ["לא", "נצרכה", "אלא", "למקום", "חתך"]) ∧
    (partPermitted false true = false ∧ partPermitted r false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ForelegReturnedAndTheCutSite
