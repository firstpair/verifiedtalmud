import VerifiedTalmud.Catalog
/-! 103a:20. Illustrate Rav Huna’s statement with fixed overhead and a constant variable expense. The passage gives no rate. Assume a separate residence duplicates fixed overhead. Compare costs without inferring an exact maintenance entitlement. -/
namespace Talmud.SharingHouseholdExpensesWithTheWidow
open Catalog

def words : List String := ["וליתבו", "לה", "כי", "יתבה", "התם", "מסייע", "ליה", "לרב", "הונא", "דאמר", "רב", "הונא", "ברכת", "הבית", "ברובה"]

abbrev totalCost (overhead perPerson residents : Nat) := overhead + perPerson * residents

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 10).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (f v n : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 5 = ["וליתבו", "לה", "כי", "יתבה", "התם"] ∧
     (words.drop 12).take 3 = ["ברכת", "הבית", "ברובה"]) ∧
    (totalCost f v (n+1) = totalCost f v n + v) := by
  refine ⟨by decide, ?_⟩
  simp [totalCost, Nat.mul_succ, Nat.add_assoc]

theorem consequence (f v n : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 5).take 10 = ["מסייע", "ליה", "לרב", "הונא", "דאמר", "רב", "הונא", "ברכת", "הבית", "ברובה"]) ∧
    (totalCost f v n + totalCost f v 1 > totalCost f v (n+1) ↔ 0 < f) := by
  refine ⟨by decide, ?_⟩
  simp only [totalCost, Nat.mul_succ]; omega

end Talmud.SharingHouseholdExpensesWithTheWidow
