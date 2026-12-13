import VerifiedTalmud.Catalog

namespace Talmud.TwilightWitnesses
open Catalog

/- SOURCE: Shabbat 34a:8–9.
MODELING: Represent each person by a Boolean indicating the first case. A true twilight flag means night. The rabbinic leniency permits separate possible evaluations rather than fixing one common time. -/

def valid (first night : Bool) := first=night
def accepted (p : Person) (first : Bool) :=
  p=rava ∧ ∃ n, valid first n

theorem separate (a b : Bool) : accepted rava a ∧ accepted rava b := by
  exact ⟨⟨rfl,a,rfl⟩,⟨rfl,b,rfl⟩⟩

theorem common (a b : Bool) :
    (∃ n, valid a n ∧ valid b n) ↔ a=b := by
  constructor
  · rintro ⟨n,x,y⟩
    exact Eq.trans x (Eq.symm y)
  · intro h
    exact ⟨b,h,rfl⟩

theorem gap (a b : Bool) :
    (accepted rava a ∧ accepted rava b ∧ ¬∃ n, valid a n ∧ valid b n) ↔ a≠b := by
  rw [common]
  exact ⟨fun h => h.2.2,fun h => ⟨(separate a b).1,(separate a b).2,h⟩⟩

end Talmud.TwilightWitnesses
