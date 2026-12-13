import VerifiedTalmud.Catalog
/-! 173b:7–8. Among the two debt parties, the clause changes the first-demand rule only for the guarantor. This model concerns priority alone. A difference in the two decisions requires different addressees and the absence of the right to choose. -/
namespace Talmud.NahmanAndTheFirstDemand
open Catalog

def paragraph7 : List String := ["אלא", "אמר", "רב", "נחמן", "מאי", "לא", "יפרע", "מן", "הערב", "לא", "יתבע", "ערב", "תחלה"]
def paragraph8 : List String := ["תניא", "נמי", "הכי", "המלוה", "את", "חבירו", "על", "ידי", "ערב", "לא", "יתבע", "ערב", "תחלה", "ואם", "אמר", "על", "מנת", "שאפרע", "ממי", "שארצה", "יתבע", "ערב", "תחלה"]

def words : List String := paragraph7 ++ paragraph8
def firstDemand (choice guarantor : Bool) := choice || !guarantor

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 4 = ["לא", "יפרע", "מן", "הערב"] ∧
     (words.drop 9).take 4 = ["לא", "יתבע", "ערב", "תחלה"] ∧
     (words.drop 28).take 5 = ["על", "מנת", "שאפרע", "ממי", "שארצה"]) ∧
    (firstDemand true g ≠ firstDemand false g ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (c a b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 16).take 6 = ["המלוה", "את", "חבירו", "על", "ידי", "ערב"] ∧
     (words.drop 10).take 3 = ["יתבע", "ערב", "תחלה"]) ∧
    (firstDemand c a ≠ firstDemand c b ↔ c = false ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> cases b <;> decide

end Talmud.NahmanAndTheFirstDemand
