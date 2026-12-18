import VerifiedTalmud.Catalog
/-! 88a:11–12. For either stalks or sheaves use a positive count through two for the initial ruling and through three for Beit Shammai. Assume the other conditions for the gift hold. Count a single group of one kind. The boundary applies independently to each kind. -/
namespace Talmud.ThreeStalksAndThreeForgottenSheaves
open Catalog

def paragraph11 : List String := ["בשעריך", "זה", "לקט", "שכחה", "פיאה", "לקט", "דתנן", "שני", "שבלין", "לקט", "שלשה", "אינן", "לקט", "שכחה", "שני", "עומרין", "שכחה", "שלשה", "אינן", "שכחה"]
def paragraph12 : List String := ["ועל", "כולן", "ב\"ש", "אומרים", "שלש", "לעני", "וארבע", "לבעל", "הבית"]

def words : List String := paragraph11 ++ paragraph12
abbrev poor1939 (limit count : Nat) := 0 < count ∧ count ≤ limit

theorem textualCase (n : Nat) :
    ((words.drop 7).take 6 = ["שני", "שבלין", "לקט", "שלשה", "אינן", "לקט"] ∧
     (words.drop 14).take 6 = ["שני", "עומרין", "שכחה", "שלשה", "אינן", "שכחה"] ∧
     (words.drop 24).take 5 = ["שלש", "לעני", "וארבע", "לבעל", "הבית"]) ∧
    (¬ (poor1939 2 n ↔ poor1939 3 n) ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold poor1939
  omega

theorem consequence (n : Nat) :
    ((words.drop 24).take 5 = ["שלש", "לעני", "וארבע", "לבעל", "הבית"]) ∧
    (poor1939 3 n ∧ ¬ poor1939 3 (n+1) ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold poor1939
  omega

end Talmud.ThreeStalksAndThreeForgottenSheaves
