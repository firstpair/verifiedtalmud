import VerifiedTalmud.Catalog
/-! 35b:1. The compartment has to follow when suspended by its strap. An unperformed test supplies no classification. If the compartment falls away the phylacteries count as old. The two outcomes are exclusive and exhaustive for a completed test. -/
namespace Talmud.TestingTheCompartmentByTheStrap
open Catalog

def words : List String := ["וא\"נ", "כל", "היכי", "דכי", "מיתלי", "ביה", "במתנא", "אתייה", "אבתריה", "חדתתא", "ואידך", "עתיקתא"]

abbrev new713 (suspended follows : Bool) := suspended && follows
abbrev old713 (suspended follows : Bool) := suspended && !follows

theorem textualCase (f : Bool) :
    ((words.drop 1).take 9 = ["כל", "היכי", "דכי", "מיתלי", "ביה", "במתנא", "אתייה", "אבתריה", "חדתתא"]) ∧
    (new713 true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s f : Bool) :
    ((words.drop 10).take 2 = ["ואידך", "עתיקתא"]) ∧
    ((new713 s f ≠ old713 s f) ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.TestingTheCompartmentByTheStrap
