import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 44a:2-5. Rebbi compares levirate betrothal to another levirate act, while the Sages compare it to ordinary betrothal.
MODEL: Test only the consequence of the two proposed analogies for the consent condition. Other requirements and competing interpretations of the baraita are outside the model.
-/
namespace Talmud.AnalogySelection
open Catalog

def passes (v : Option Person) (levirate ordinary consent : Prop) :=
  ((if v=some «rabi» then levirate else ordinary) → consent)

theorem split (l o c : Prop) :
    passes (some «rabi») l o c ∧ ¬passes none l o c ↔ ¬l ∧ o ∧ ¬c := by
  simp [passes] <;> grind

theorem identical (l o : Prop) :
    (∀ c, passes (some «rabi») l o c ↔ passes none l o c) ↔ (l↔o) := by
  constructor
  · intro h; have a:=h False; simp [passes] at a; grind
  · intro h c; simp [passes,h]

end Talmud.AnalogySelection
