import VerifiedTalmud.Catalog

namespace Talmud.IntoxicatedCup
open Catalog
set_option autoImplicit false

def speech (i n c o : Prop) := ((n ↔ ¬i) ∧ c ∧ (o ↔ n))

theorem diagnostic (i n c o : Prop) (x : speech i n c o) : (c ∧ ¬o ↔ i) ∧ (o → ¬i ∧ n) := by
  unfold speech at *
  grind

theorem ambiguous (c : Prop) : (∃ n o : Prop, speech True n c o) ∧ (∃ n o : Prop, speech False n c o) ↔ c := by
  unfold speech at *
  constructor
  · rintro ⟨⟨n,o,h⟩,_⟩
    exact h.2.1
  · intro h
    exact ⟨⟨False,False,by grind⟩,⟨True,True,by grind⟩⟩

end Talmud.IntoxicatedCup
