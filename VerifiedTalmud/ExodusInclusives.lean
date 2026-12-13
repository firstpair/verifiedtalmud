import VerifiedTalmud.Catalog

namespace Talmud.ExodusInclusives
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 1:6:1.
MODELING: Represent the two expansions of the word all by separate coordinates of a hypothetical calendar. The Sages add an era, Ben Zoma adds a part of the day. Absence from an expansion never means denial of the underlying obligation. -/

def adds (p : Person) (night : Prop) := p = «shimon-b-zoma» ∧ night
def sages (future : Prop) := future

theorem same (night future : Prop) :
    (adds «shimon-b-zoma» night ↔ sages future) ↔ (night ↔ future) := by
  simp [adds,sages]

theorem incomparable :
    (∃ n f, adds «shimon-b-zoma» n ∧ ¬sages f) ∧
    (∃ n f, sages f ∧ ¬adds «shimon-b-zoma» n) := by
  exact ⟨⟨True,False,by simp [adds,sages]⟩,⟨False,True,by simp [adds,sages]⟩⟩

theorem noReduction :
    ¬ ∃ byEra : Prop → Prop, ∀ n f, byEra (sages f) ↔ adds «shimon-b-zoma» n := by
  rintro ⟨g,h⟩
  have a := h False False
  have b := h True False
  simp [adds] at a b
  contradiction

end Talmud.ExodusInclusives
