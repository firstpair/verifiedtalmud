import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 9:2:1-3. Yoḥanan assigns the shaving cutoff to Rabbi Eliezer and the blood rite cutoff to the Sages.
MODEL: Assume blood rite no later than shaving. Event times give the first instant after each act. Known impurity always cancels in this comparison.
-/
namespace Talmud.HiddenDiscovery
open Catalog

def cancels (v : Option Person) (known : Prop) (blood shave news : Nat) :=
  known ∨ news < if v=some «rabbi-eliezer-b-hyrcanus» then shave else blood

theorem interval (k : Prop) (b s t : Nat) (h : b≤s) :
    ¬(cancels (some «rabbi-eliezer-b-hyrcanus») k b s t ↔ cancels none k b s t) ↔ ¬k ∧ b≤t ∧ t<s := by
  simp [cancels]; by_cases e:k <;> simp [e] <;> omega

theorem collapse (b s : Nat) :
    (∀ t, cancels (some «rabbi-eliezer-b-hyrcanus») False b s t ↔ cancels none False b s t) ↔ b=s := by
  simp [cancels]; constructor
  · intro h; have u:=h b; have v:=h s; omega
  · intro h; simp [h]

end Talmud.HiddenDiscovery
