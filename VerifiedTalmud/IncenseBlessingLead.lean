import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 43a:13. Zeira reports a blessing from the rise of smoke and asks about the interval before smelling. The reply compares intended eating.
MODEL: Test the anticipatory interval only, requiring intention and excluding the instant of actual perception.
-/
namespace Talmud.IncenseBlessingLead
open Catalog

def test (v : Person) (rising blessing smell : Nat) (intent : Prop) := v=«rav-zera» ∧ intent ∧ rising≤blessing ∧ blessing<smell

theorem criterion (r s : Nat) (i : Prop) :
    (∃ b, test «rav-zera» r b s i) ↔ i ∧ r<s := by
  constructor
  · rintro ⟨b,_,x,y,z⟩
    exact ⟨x,by omega⟩
  · intro h
    exact ⟨r,rfl,h.1,by omega⟩

theorem boundary (r b s k : Nat) (i : Prop) (h : test «rav-zera» r b s i) :
    test «rav-zera» r (b+k) s i ↔ k<s-b := by
  simp [test] at * <;> grind

end Talmud.IncenseBlessingLead
