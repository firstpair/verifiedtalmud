import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 6:1:5. Eliezer and the Sages on unmixed and mixed wine.
MODEL: vine versus tree and washing permitted versus barred. Follow
the Yerushalmi for washing, with a separate reversal test per note 24.
-/
namespace Talmud.WineBlessing
open Catalog

def matchRule (view : Option Person) (mixed vine wash : Prop) :=
  (view = some «rabbi-eliezer-b-hyrcanus» ∧ (vine ↔ mixed) ∧ (wash ↔ mixed)) ∨
  (view = none ∧ vine ∧ wash)

theorem common (m : Prop) :
    (∃ b w, matchRule (some «rabbi-eliezer-b-hyrcanus») m b w ∧
      matchRule none m b w) ↔ m := by
  constructor
  · rintro ⟨b,w,h,k⟩
    unfold matchRule at h k
    grind
  · intro a
    exact ⟨True,True,by simp [matchRule,a]⟩

theorem infer (m b w : Prop) (v : Option Person) (h : matchRule v m b w) :
    (¬w ↔ v = some «rabbi-eliezer-b-hyrcanus» ∧ ¬m) ∧ (w ↔ b) := by
  unfold matchRule at h
  grind

theorem reversal (m b w : Prop) (v : Option Person) (h : matchRule v m b w) :
    ¬∃ x y, matchRule x y b (¬w) := by
  rintro ⟨x,y,q⟩
  have := (infer m b w v h).2
  have := (infer y b (¬w) x q).2
  grind

end Talmud.WineBlessing
