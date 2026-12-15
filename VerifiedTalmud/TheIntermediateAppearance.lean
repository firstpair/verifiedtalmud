import VerifiedTalmud.Catalog
/-! 137b:5. Use the aligned explanation of Shmuel’s stricter reading and Rabban Shimon ben Gamliel’s narrower requirement. The three appearance classes exhaust this comparison. -/
namespace Talmud.TheIntermediateAppearance
open Catalog

def words : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "נראה", "ואינו", "נראה:"]

inductive Appearance where | absent | partialView | full deriving DecidableEq
abbrev strict (a : Appearance) := a ≠ .full
abbrev lenient (a : Appearance) := a = .absent

theorem textualCase (a : Appearance) :
    ((words.drop 0).take 7 = ["מאי", "בינייהו", "איכא", "בינייהו", "נראה", "ואינו", "נראה:"]) ∧
    ((strict a ∧ ¬ lenient a) ↔ a = .partialView) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Appearance) :
    ((words.drop 4).take 3 = ["נראה", "ואינו", "נראה:"]) ∧
    (lenient a → strict a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheIntermediateAppearance
