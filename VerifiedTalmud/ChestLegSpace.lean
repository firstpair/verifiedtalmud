import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 31a:1-2. Yose excludes the interval between supports. Shimon Shezuri counts it below one handbreadth.
MODEL: Hold the rest of the chest measure fixed. Count height in tenths of a handbreadth and volumes in whole se’a. The forty-se’a threshold follows the English gloss.
-/
namespace Talmud.ChestLegSpace
open Catalog

def large (v : Person) (h base extra : Nat) :=
  40≤base + if v=«rabbi-shimon-shezuri» ∧ h<10 then extra else 0

theorem crossing (h b e : Nat) :
    large «rabbi-shimon-shezuri» h b e ∧ ¬large «rabbi-yose-b-chalafta» h b e ↔ h<10 ∧ b<40 ∧ 40-b≤e := by
  simp [large,«rabbi-shimon-shezuri»,«rabbi-yose-b-chalafta»]; split <;> omega

theorem raise (h b e : Nat) :
    large «rabbi-shimon-shezuri» h b e ∧ ¬large «rabbi-shimon-shezuri» (h+1) b e ↔ h=9 ∧ b<40 ∧ 40≤b+e := by
  simp [large]; split <;> split <;> omega

end Talmud.ChestLegSpace
