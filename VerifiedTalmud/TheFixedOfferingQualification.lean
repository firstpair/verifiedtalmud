import VerifiedTalmud.Catalog
/-! 6b:17–18. Assume the class of offenses discussed in the objection. Model absence of precedent as a bar for the sake of the argument. The fragment begins a challenge. Reopening the variable case does not decide liability. -/
namespace Talmud.TheFixedOfferingQualification
open Catalog

def paragraph17 : List String := ["ואימא", "תרומה", "שהזהיר", "וענש", "לא", "אשכחן", "עון", "מיתה", "דחייב", "עליה", "קרבן"]
def paragraph18 : List String := ["אימא", "ה\"מ", "קרבן", "קבוע", "אבל"]

def words : List String := paragraph17 ++ paragraph18
inductive Scale where | fixed | variable deriving DecidableEq
abbrev rulesOut (narrow : Bool) (s : Scale) := narrow = false ∨ s = .fixed

theorem textualCase (n : Bool) :
    ((words.drop 0).take 4 = ["ואימא", "תרומה", "שהזהיר", "וענש"] ∧
     (words.drop 4).take 7 = ["לא", "אשכחן", "עון", "מיתה", "דחייב", "עליה", "קרבן"]) ∧
    (rulesOut n .fixed) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (s : Scale) :
    ((words.drop 11).take 5 = ["אימא", "ה\"מ", "קרבן", "קבוע", "אבל"]) ∧
    ((rulesOut false s ∧ ¬ rulesOut true s) ↔ s = .variable) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheFixedOfferingQualification
