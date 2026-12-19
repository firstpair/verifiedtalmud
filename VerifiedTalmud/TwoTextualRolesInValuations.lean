import VerifiedTalmud.Catalog
/-! 28b:19. The objection in the discussion of Rav cites the baraita’s two statutory schedules. Model eligibility for each as a textual question, without assigning present-day personal classifications. The continuation at 29a assigns the ordinary terms a role in distinguishing the two rates. Assume each independent expression can carry one role. Exactly one available expression suffices for the distinction but leaves none for an exclusion. -/
namespace Talmud.TwoTextualRolesInValuations
open Catalog

def words : List String := ["טעמא", "דכתיב", "הזכר", "ואם", "נקבה", "הא", "מזכר", "ונקבה", "לא", "ממעט", "ההוא", "מבעי", "ליה"]

def context28bp9 : List String := ["ורב", "מאי", "שנא", "ביאת", "מקדש", "דלא", "דכתיב", "מזכר", "ועד", "נקבה", "תשלחו", "זכר", "ודאי", "נקבה", "ודאית", "ולא", "טומטום", "ואנדרוגינוס"]
def context28bp18 : List String := ["ותניא", "הזכר", "ולא", "טומטום", "ואנדרוגינוס", "יכול", "לא", "יהא", "בערך", "איש", "אבל", "יהא", "בערך", "אשה", "תלמוד", "לומר", "הזכר", "ואם", "נקבה", "זכר", "ודאי", "נקבה", "ודאית", "ולא", "טומטום", "ואנדרוגינוס"]
def context29ap1 : List String := ["לחלק", "בין", "ערך", "איש", "לערך", "אשה"]
def excluded (maleRoute femaleRoute : Bool) := !maleRoute && !femaleRoute
def capacity (independent roles : Nat) := roles ≤ independent
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context28bp9.drop 0).take 1 = ["ורב"]) else
  false

theorem textualCase (other : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["טעמא", "דכתיב", "הזכר", "ואם", "נקבה"]) ∧
    (((context28bp18.drop 5).take 9 = ["יכול", "לא", "יהא", "בערך", "איש", "אבל", "יהא", "בערך", "אשה"]) ∧ (excluded false other = true ↔ other = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases other <;> decide

theorem consequence (slots : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 5).take 8 = ["הא", "מזכר", "ונקבה", "לא", "ממעט", "ההוא", "מבעי", "ליה"]) ∧
    (((context29ap1.drop 0).take 6 = ["לחלק", "בין", "ערך", "איש", "לערך", "אשה"]) ∧ ((capacity slots 1 ∧ ¬ capacity slots 2) ↔ slots = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold capacity
  omega

end Talmud.TwoTextualRolesInValuations
