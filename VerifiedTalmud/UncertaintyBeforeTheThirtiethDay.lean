import VerifiedTalmud.Catalog
/-! 136a:1. The preceding page infers uncertainty before thirty days from Rabban Shimon ben Gamliel’s statement. At eight days that sufficient threshold has not been reached. Lack of this evidence leaves the status open. Rav Adda bar Ahava responds by cases in the next paragraph. Assuming duty on one branch and absence of the alleged violation on the other gives a disjunction without establishing viability. -/
namespace Talmud.UncertaintyBeforeTheThirtiethDay
open Catalog

def words : List String := ["מימהל", "היכי", "מהלינן", "ליה"]

abbrev certain880 (days : Nat) := 30 ≤ days
abbrev dilemma880 (viable duty exempt : Prop) := (viable → duty) ∧ (¬ viable → exempt)

theorem textualCase (day : Nat) :
    ((words.drop 0).take 4 = ["מימהל", "היכי", "מהלינן", "ליה"]) ∧
    (day = 8 → ¬ certain880 day ∧ certain880 (day + 22)) := by
  refine ⟨by decide, ?_⟩
  unfold certain880
  omega

theorem consequence (viable duty exempt : Prop) :
    ((words.drop 0).take 4 = ["מימהל", "היכי", "מהלינן", "ליה"]) ∧
    (dilemma880 viable duty exempt → duty ∨ exempt) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact (Classical.em viable).elim (fun v => Or.inl (h.1 v)) (fun v => Or.inr (h.2 v))

end Talmud.UncertaintyBeforeTheThirtiethDay
