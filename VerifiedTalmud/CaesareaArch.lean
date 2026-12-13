import VerifiedTalmud.Catalog

namespace Talmud.CaesareaArch
open Catalog

/- SOURCE: Jerusalem Nazir 7:1:8–9. No reproach is reported in the
teaching episode. In Caesarea distinguish walking under the arch,
leaving the party and later rejoining it from the disputed motive
for withholding an account of the intervening discussion.
MODELING: Silence alone supplies neither approval nor condemnation. -/

def contrast (via : Person) (cross : Person → Prop) :=
  via = «rebbi-nihumi-b-rebbi-hiyya-b-abba» ∧
    ¬ cross «rabbi-chiyya-b-abba» ∧ cross «rabbi-ammi»

theorem noUniformConduct (cross : Person → Prop)
    (h : contrast «rebbi-nihumi-b-rebbi-hiyya-b-abba» cross) :
    ¬ (cross «rabbi-ammi» ↔ cross «rabbi-chiyya-b-abba») := by
  exact fun k => h.2.1 (k.mp h.2.2)

theorem attributionOpen (cross : Person → Prop)
    (h : contrast «rebbi-nihumi-b-rebbi-hiyya-b-abba» cross)
    (allowed : Person → Prop) (bridge : ∀ p, cross p → allowed p) :
    allowed «rabbi-ammi» ∧
      (¬ allowed «rabbi-chiyya-b-abba» ↔ (allowed «rabbi-chiyya-b-abba» → cross «rabbi-chiyya-b-abba»)) := by
  exact ⟨bridge _ h.2.2,⟨fun n a => (n a).elim,fun k a => h.2.1 (k a)⟩⟩

def apart (who : Person) (left joined t : Nat) :=
  who = «rabbi-kohen» ∧ left ≤ t ∧ t < joined

theorem missed (a b : Nat) :
    (∃ t, apart «rabbi-kohen» a b t) ↔ a < b := by
  simp only [apart,true_and,eq_self]
  exact ⟨by rintro ⟨t,h,k⟩; omega, fun h => ⟨a,Nat.le_refl _,h⟩⟩

theorem earlierUnknown (b : Nat) (h : 0 < b) :
    ∃ a c t, a < b ∧ c < b+1 ∧ apart «rabbi-kohen» a (b+1) t ∧
      ¬ apart «rabbi-kohen» c (b+1) t := by
  exact ⟨0,b,0,h,Nat.lt_succ_self _,⟨rfl,Nat.le_refl _,by omega⟩,fun k => by
    have := k.2.1
    omega⟩

end Talmud.CaesareaArch
