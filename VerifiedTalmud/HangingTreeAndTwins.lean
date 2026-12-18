import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 46b:4–5. The first flag marks a tree still attached to the ground. The second marks Rabbi Yosei’s view that it lacks both detaching and burial. Count the one made king and the one who became a bandit. Rabbi Meir, who tells the parable, appears only in abbreviation. -/
namespace Talmud.HangingTreeAndTwins
open Catalog

def paragraph4 : List String := ["ר'", "יוסי", "אומר", "מי", "שאינו", "מחוסר", "אלא", "קבורה", "יצא", "זה", "שמחוסר", "תלישה", "וקבורה", "ורבנן", "תלישה", "לאו", "כלום", "היא:"]
def paragraph5 : List String := ["כלומר", "מפני", "מה", "זה", "תלוי", "מפני", "שבירך", "כו':", "תניא", "אומר", "ר\"מ", "משלו", "משל", "למה", "הדבר", "דומה", "לשני", "אחים", "תאומים", "בעיר", "אחת", "אחד", "מינוהו", "מלך", "ואחד", "יצא", "לליסטיות", "צוה", "המלך", "ותלאוהו", "כל", "הרואה", "אותו", "אומר", "המלך", "תלוי", "צוה", "המלך", "והורידוהו:"]

def words : List String := paragraph4 ++ paragraph5
abbrev fitForHanging (attached yoseView : Bool) := !(attached && yoseView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 2 = ["יוסי", "אומר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((paragraph5.drop 10).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (a : Bool) :
    (participant «rabbi-meir» = true) ∧
    ((inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 13).take 5 = ["ורבנן", "תלישה", "לאו", "כלום", "היא:"]) ∧
    (fitForHanging a false = true ∧ (fitForHanging a true = true ↔ a = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (k b : Nat) :
    (participant «rabbi-meir» = true) ∧
    ((inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 34).take 5 = ["לשני", "אחים", "תאומים", "בעיר", "אחת"]) ∧
    (k = 1 → b = 1 → k + b = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HangingTreeAndTwins
