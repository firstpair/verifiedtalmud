import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 25b:17. Three positions on entry and payment when the ancestral field remains unredeemed.
MODEL: Count completed jubilees with no intervening redemption. A single field can enter only once.
-/
namespace Talmud.JubileeEntry
open Catalog

def enters (v : Person) (cycles : Nat) :=
  0<cycles ∧ v≠«rabbi-eliezer-b-hyrcanus»

def due (v : Person) (cycles price : Nat) :=
  if v=«rabbi-yehudah-b-ilai» ∧ 0<cycles then price else 0

theorem middle (k p : Nat) :
    (enters «shimon-bar-yochai» k ∧ ¬enters «rabbi-eliezer-b-hyrcanus» k ∧
      due «shimon-bar-yochai» k p < due «rabbi-yehudah-b-ilai» k p) ↔ k>0 ∧ p>0 := by
  by_cases h : 0<k <;> simp [enters,due,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»,h]

theorem repeated (m n : Nat) (h : 0<m) :
    (enters «rabbi-eliezer-b-hyrcanus» (m+n) ↔ enters «rabbi-eliezer-b-hyrcanus» m) ∧
    due «rabbi-yehudah-b-ilai» (m+n) 1 = due «rabbi-yehudah-b-ilai» m 1 := by
  simp [enters,due,h] <;> omega

end Talmud.JubileeEntry
