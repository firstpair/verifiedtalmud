import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 10:1:7. The anonymous teaching contrasts consumption and inheritance. Symmachus distinguishes adults and minors. Mana considers a more specific plea about an accounting.
MODEL: isolate the initial age and transfer tests before any independent defense.
-/
namespace Talmud.InheritedRestitution
open Catalog

def owe (v : Person) (adult inherited : Prop) :=
  v = «sumkhos» ∧ adult ∧ inherited

theorem disagreement (a h : Prop) :
    (h ∧ ¬owe «sumkhos» a h) ↔ h ∧ ¬a := by
  simp [owe]
  grind

theorem mixed {X : Type} (adult inherited : X → Prop) :
    (∃ i, owe «sumkhos» (adult i) (inherited i)) ∧
    (¬∀ i, inherited i → owe «sumkhos» (adult i) (inherited i)) ↔
    ∃ i j, inherited i ∧ inherited j ∧ adult i ∧ ¬adult j := by
  simp [owe]
  grind

def recoverable (v : Person) (land object : Prop) :=
  (v = «rabbi-yonatan» ∧ land) ∨ (v = «rabbi-shimon-b-lakish» ∧ object)

theorem assetTest (l o : Prop) :
    ¬(recoverable «rabbi-yonatan» l o ↔ recoverable «rabbi-shimon-b-lakish» l o) ↔
      ¬(l ↔ o) := by
  simp [recoverable,«rabbi-yonatan»,«rabbi-shimon-b-lakish»]

end Talmud.InheritedRestitution
