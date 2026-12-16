import VerifiedTalmud.Catalog
/-! 17a:14. Apply the preceding discussion of out-of-order reading to three successive portions of any of the three recitations. Indices record when each portion was read. Shema and prayer share the same ordering test. Even with endpoints in order the middle portion can be out of place on either side. -/
namespace Talmud.OrderInHallelShemaAndPrayer
open Catalog

def words : List String := ["תנא", "וכן", "בהלל", "וכן", "בקריאת", "שמע", "ובתפלה"]

inductive Recital177 where | hallel | shema | prayer deriving DecidableEq
abbrev ordered177 (_ : Recital177) (a b c : Nat) := a < b ∧ b < c

theorem textualCase (r : Recital177) (a b c : Nat) :
    ((words.drop 1).take 6 = ["וכן", "בהלל", "וכן", "בקריאת", "שמע", "ובתפלה"]) ∧
    (ordered177 r a b c → ¬ ordered177 r b a c) := by
  refine ⟨by decide, ?_⟩
  unfold ordered177; omega

theorem consequence (a b c : Nat) :
    ((words.drop 3).take 4 = ["וכן", "בקריאת", "שמע", "ובתפלה"]) ∧
    (a < c → (¬ ordered177 .shema a b c ↔ b ≤ a ∨ c ≤ b) ∧ (ordered177 .prayer a b c ↔ ordered177 .shema a b c)) := by
  refine ⟨by decide, ?_⟩
  unfold ordered177
  omega

end Talmud.OrderInHallelShemaAndPrayer
