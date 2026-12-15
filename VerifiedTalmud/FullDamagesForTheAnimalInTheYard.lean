import VerifiedTalmud.Catalog
/-! 16b:6. Use common monetary units and hold the assessed loss fixed. The report appears as an objection. Condition on the existence of a whole-unit half payment. The difference equals the half payment itself. -/
namespace Talmud.FullDamagesForTheAnimalInTheYard
open Catalog

def words : List String := ["והתניא", "וכן", "חיה", "שנכנסה", "לחצר", "הניזק", "טרפה", "בהמה", "ואכלה", "בשר", "משלם", "נזק", "שלם"]

abbrev full75 (loss paid : Nat) := paid = loss
abbrev half75 (loss paid : Nat) := 2 * paid = loss

theorem textualCase (d p : Nat) :
    ((words.drop 2).take 11 = ["חיה", "שנכנסה", "לחצר", "הניזק", "טרפה", "בהמה", "ואכלה", "בשר", "משלם", "נזק", "שלם"]) ∧
    (full75 d p → (half75 d p ↔ d = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold full75 half75
  omega

theorem consequence (d p q : Nat) :
    ((words.drop 6).take 7 = ["טרפה", "בהמה", "ואכלה", "בשר", "משלם", "נזק", "שלם"]) ∧
    (0 < d → full75 d p → half75 d q → q < p ∧ p - q = q) := by
  refine ⟨by decide, ?_⟩
  unfold full75 half75
  omega

end Talmud.FullDamagesForTheAnimalInTheYard
