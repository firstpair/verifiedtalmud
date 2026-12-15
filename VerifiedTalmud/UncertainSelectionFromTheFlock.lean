import VerifiedTalmud.Catalog
/-! 36b:13–15. Index the flock from zero and place the marked subset first by relabeling. Every animal remains a possible selection. Bound the marked count by flock size. This formalizes the counterfactual supporting owner credibility. -/
namespace Talmud.UncertainSelectionFromTheFlock
open Catalog

def paragraph13 : List String := ["מתני׳", "הכל", "נאמנין", "על", "מומי", "מעשר."]
def paragraph14 : List String := ["גמ׳", "מ\"ט", "דאי", "בעי", "שדי", "ביה", "מומא", "מעיקרא", "מי", "ידע", "הי", "נפיק"]
def paragraph15 : List String := ["וכי", "תימא", "מפיק", "ליה", "בריש", "עשרה", "(ויקרא", "כז,", "לג)", "לא", "יבקר", "בין", "טוב", "לרע", "אמר", "רחמנא", "אלא", "דאי", "בעי", "שדי", "ביה", "מומא", "בכולי", "עדריה:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev guaranteed (marked flock : Nat) := ∀ i : Nat, i < flock → i < marked

theorem textualCase (m n : Nat) :
    ((words.drop 14).take 4 = ["מי", "ידע", "הי", "נפיק"]) ∧
    (m < n → ¬ guaranteed m n) := by
  refine ⟨by decide, ?_⟩
  intro h all; exact Nat.lt_irrefl m (all m h)

theorem consequence (m n : Nat) :
    ((words.drop 27).take 5 = ["לא", "יבקר", "בין", "טוב", "לרע"] ∧
     (words.drop 34).take 8 = ["אלא", "דאי", "בעי", "שדי", "ביה", "מומא", "בכולי", "עדריה:"]) ∧
    (m ≤ n → (guaranteed m n ↔ m = n)) := by
  refine ⟨by decide, ?_⟩
  intro h; constructor
  · intro all; apply Classical.byContradiction; intro ne; have bad := all m (by omega); omega
  · intro eq i hi; omega

end Talmud.UncertainSelectionFromTheFlock
