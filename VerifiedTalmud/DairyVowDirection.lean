import VerifiedTalmud.Catalog
/-! 51b:9. Model the two directed extensions separately from Abba Shaul’s cheese ruling. -/
namespace Talmud.DairyVowDirection
open Catalog

inductive Food where | milk | whey deriving DecidableEq
def covers (p : Person) (vow food : Food) :=
  vow = food ∨ (p = «rabbi-yose-b-chalafta» ∧ vow = .milk ∧ food = .whey)
theorem asymmetric (a b : Food) :
    (covers «rabbi-yose-b-chalafta» a b ∧ ¬ covers «rabbi-yose-b-chalafta» b a) ↔ a = .milk ∧ b = .whey := by
  cases a <;> cases b <;> simp [covers]
def cheese (p : Person) : List Bool := if p = «abba-shaul» then [true,false] else []
theorem salt (b : Bool) : b ∈ cheese «abba-shaul» ∧ (!b) ∈ cheese «abba-shaul» := by cases b <;> decide

end Talmud.DairyVowDirection
