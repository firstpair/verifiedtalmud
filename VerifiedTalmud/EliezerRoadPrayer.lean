import VerifiedTalmud.Catalog
/-! 29b:11. Reading the two listed hazards as alternatives, Rabbi Eliezer’s short prayer is called for with either hazard alone and with both together. Removing the robber hazard eliminates the stated reason for the short form exactly when wild animals posed no independent danger and robbers were present. -/
namespace Talmud.EliezerRoadPrayer
open Catalog

def words : List String := ["ת\"ר", "המהלך", "במקום", "גדודי", "חיה", "ולסטים", "מתפלל", "תפלה", "קצרה", "ואיזה", "היא", "תפלה", "קצרה", "ר'", "אליעזר", "אומר", "עשה", "רצונך", "בשמים", "ממעל", "ותן", "נחת", "רוח", "ליראיך", "מתחת", "והטוב", "בעיניך", "עשה", "בא\"י", "שומע", "תפלה"]

def shortForm (wild robbers : Bool) := wild || robbers

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 13).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (w r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 8 = ["המהלך", "במקום", "גדודי", "חיה", "ולסטים", "מתפלל", "תפלה", "קצרה"] ∧
     (words.drop 13).take 12 = ["ר'", "אליעזר", "אומר", "עשה", "רצונך", "בשמים", "ממעל", "ותן", "נחת", "רוח", "ליראיך", "מתחת"]) ∧
    (shortForm w r = true ↔ w = true ∨ r = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

theorem consequence (w r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 8 = ["המהלך", "במקום", "גדודי", "חיה", "ולסטים", "מתפלל", "תפלה", "קצרה"] ∧
     (words.drop 28).take 3 = ["בא\"י", "שומע", "תפלה"]) ∧
    (shortForm w r ≠ shortForm w false ↔ w = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

end Talmud.EliezerRoadPrayer
