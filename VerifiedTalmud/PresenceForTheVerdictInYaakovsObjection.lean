import VerifiedTalmud.Catalog
/-! 45a:7–8. The analogy extends the presence requirement from a person to the ox regardless of ability to present a defense. Yaakov grounds the requirement in capacity to argue. In this pair only the human party can present claims. -/
namespace Talmud.PresenceForTheVerdictInYaakovsObjection
open Catalog

def paragraph7 : List String := ["מאי", "טעמא", "דרבנן", "(שמות", "כא,", "כט)", "השור", "יסקל", "וגם", "בעליו", "יומת", "כמיתת", "הבעלים", "כך", "מיתת", "השור", "מה", "בעלים", "בפניהם", "אף", "שור", "בפניו"]
def paragraph8 : List String := ["ור'", "יעקב", "בשלמא", "בעלים", "בני", "טענה", "נינהו", "אלא", "שור", "בר", "טענתא", "הוא:"]

def words : List String := paragraph7 ++ paragraph8
abbrev requires128 (analogy canArgue : Bool) := analogy || canArgue

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-qorshai» then decide ((words.drop 22).take 2 = ["ור'", "יעקב"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 16).take 6 = ["מה", "בעלים", "בפניהם", "אף", "שור", "בפניו"]) ∧
    (requires128 true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 22).take 12 = ["ור'", "יעקב", "בשלמא", "בעלים", "בני", "טענה", "נינהו", "אלא", "שור", "בר", "טענתא", "הוא:"]) ∧
    (requires128 true a ≠ requires128 false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PresenceForTheVerdictInYaakovsObjection
