import VerifiedTalmud.Catalog
/-! 94b:1–2. Use the aligned ten-cubit bound for an otherwise ordinary entrance. A corner fails the placement test irrespective of width. Compare the one-sided case with the question about two sides in a house. Leave the proposed extension open. -/
namespace Talmud.TheCornerOpeningAndTheRoofEdge
open Catalog

def paragraph1 : List String := ["וכגון", "שנפרצה", "בקרן", "זוית", "דפיתחא", "בקרן", "זוית", "לא", "עבדי", "אינשי:"]
def paragraph2 : List String := ["וכן", "בית", "שנפרץ", "משתי", "רוחותיו:", "מאי", "שנא", "מרוח", "אחת", "דאמרינן", "פי", "תקרה", "יורד", "וסותם", "משתי", "רוחות", "נמי", "לימא", "פי", "תקרה", "יורד", "וסותם"]

def words : List String := paragraph1 ++ paragraph2
abbrev doorway (corner : Bool) (width : Nat) := corner = false ∧ 0 < width ∧ width ≤ 10
abbrev closure (general : Bool) (sides : Nat) := sides = 1 ∨ (general = true ∧ sides = 2)

theorem textualCase (n : Nat) :
    ((words.drop 1).take 9 = ["שנפרצה", "בקרן", "זוית", "דפיתחא", "בקרן", "זוית", "לא", "עבדי", "אינשי:"]) ∧
    (0 < n → n ≤ 10 → doorway false n ∧ ¬ doorway true n) := by
  refine ⟨by decide, ?_⟩
  simp [doorway] <;> omega

theorem consequence (n : Nat) :
    ((words.drop 17).take 7 = ["מרוח", "אחת", "דאמרינן", "פי", "תקרה", "יורד", "וסותם"] ∧
     (words.drop 24).take 8 = ["משתי", "רוחות", "נמי", "לימא", "פי", "תקרה", "יורד", "וסותם"]) ∧
    ((closure true n ∧ ¬ closure false n) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  simp [closure] <;> omega

end Talmud.TheCornerOpeningAndTheRoofEdge
