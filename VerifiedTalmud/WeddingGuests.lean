import VerifiedTalmud.Catalog

namespace Talmud.WeddingGuests
open Catalog
set_option autoImplicit false

/-! A recommendation to sleep inside need not deny an exemption.
The stronger reading takes it to be a declaration of duty. -/
inductive Case where | shop | mana | isaac
def advised : Case → Person
  | .shop => «rebbi-eudaimon-the-salt-dealer»
  | .mana => «rabbi-mana-(ii)»
  | .isaac => «rebbi-isaac-b-marion»

def bestMan (c : Case) := c = .mana ∨ c = .isaac
def groom : Case → Option Person
  | .mana => some «rebbi-jacob-b-yafliti»
  | _ => none

theorem wedding_pair (c : Case) :
    bestMan c ↔ advised c = «rabbi-mana-(ii)» ∨ advised c = «rebbi-isaac-b-marion» := by
  cases c <;> simp [bestMan,advised] <;> decide

theorem unnamed (c : Case) :
    bestMan c ∧ groom c ≠ some «rebbi-jacob-b-yafliti» ↔
      advised c = «rebbi-isaac-b-marion» := by
  cases c <;> simp [bestMan,groom,advised] <;> decide

def reconcile (binding : Person → Prop) :=
  ∃ duty : Case → Prop, (∀ c, bestMan c → ¬ duty c) ∧
    ∀ c, binding (advised c) → duty c

theorem exact_limit (b : Person → Prop) :
    reconcile b ↔ ¬b «rabbi-mana-(ii)» ∧ ¬b «rebbi-isaac-b-marion» := by
  constructor
  · rintro ⟨d,e,k⟩
    exact ⟨fun h => e .mana (Or.inl rfl) (k .mana h),fun h => e .isaac (Or.inr rfl) (k .isaac h)⟩
  · rintro ⟨m,i⟩
    refine ⟨fun c => b (advised c),?_,fun _ h => h⟩
    intro c h
    rcases h with rfl | rfl
    · exact m
    · exact i

theorem shop_independent :
    reconcile (fun p => p = «rebbi-eudaimon-the-salt-dealer») := by
  rw [exact_limit]
  decide

theorem no_uniform_duty : ¬reconcile (fun _ => True) := by
  simp [exact_limit]

end Talmud.WeddingGuests
