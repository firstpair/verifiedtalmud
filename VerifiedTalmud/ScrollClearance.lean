import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 10:3:1. The two named rooftop rulings, retaining the Mishnah's attribution to Judah despite the correction in :4.
MODEL: Ground contact as zero. Count discrete clearances from zero through a given maximum.
-/
namespace Talmud.ScrollClearance
open Catalog

def roll (v : Person) (h : Nat) :=
  (v=«rabbi-yehudah-b-ilai» ∧ 0<h) ∨ v=«shimon-bar-yochai»

theorem splitAtGround (h : Nat) :
    (roll «shimon-bar-yochai» h ∧ ¬roll «rabbi-yehudah-b-ilai» h) ↔ h = 0 := by
  simp [roll, «shimon-bar-yochai», «rabbi-yehudah-b-ilai»]

theorem allOnInterval (lo hi : Nat) (ord : lo ≤ hi) :
    (∀ h, lo ≤ h → h ≤ hi → (roll «shimon-bar-yochai» h ↔ roll «rabbi-yehudah-b-ilai» h)) ↔ 0 < lo := by
  simp [roll, «shimon-bar-yochai», «rabbi-yehudah-b-ilai»]
  exact ⟨fun f => f lo (by omega) ord, fun k h l _ => by omega⟩

end Talmud.ScrollClearance
