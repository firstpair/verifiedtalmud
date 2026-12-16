import VerifiedTalmud.Catalog
/-! 49b:10. Model the preceding discussion with thirty-eight fixed occurrences. Each disputed verse contributes zero or one. Reaching thirty-nine selects exactly one. Counting Joseph’s labor and treating the Tabernacle verse as completion of preparations gives the same total as the reverse choice. The text leaves the issue open. -/
namespace Talmud.WhichLaborCompletesTheCount
open Catalog

def words : List String := ["או", "דילמא", "ויבא", "הביתה", "לעשות", "מלאכתו", "ממנינא", "הוא", "והאי", "והמלאכה", "היתה", "דים", "הכי", "קאמר", "דשלים", "ליה", "עבידתא", "תיקו"]

abbrev total242 (joseph tabernacle : Nat) := 38 + joseph + tabernacle

theorem textualCase (j t : Nat) :
    ((words.drop 2).take 6 = ["ויבא", "הביתה", "לעשות", "מלאכתו", "ממנינא", "הוא"] ∧
     (words.drop 9).take 3 = ["והמלאכה", "היתה", "דים"]) ∧
    (total242 j t = 39 ↔ (j = 1 ∧ t = 0) ∨ (j = 0 ∧ t = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold total242
  omega

theorem consequence  :
    ((words.drop 14).take 4 = ["דשלים", "ליה", "עבידתא", "תיקו"]) ∧
    (total242 1 0 = 39 ∧ total242 0 1 = 39 ∧ ((1,0) : Nat × Nat) ≠ (0,1)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhichLaborCompletesTheCount
