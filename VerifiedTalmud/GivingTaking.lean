import VerifiedTalmud.Catalog

namespace Talmud.GivingTaking
open Catalog
set_option autoImplicit false

def account (p : Person) (t m c : Prop) := p=«rebbi-yudan-b-pelaya» ∧ (m ∧ (t ↔ c))

theorem mercy (t m c : Prop) (x : account «rebbi-yudan-b-pelaya» t m c) : account «rebbi-yudan-b-pelaya» (¬t) m (¬c) ∧ ¬account «rebbi-yudan-b-pelaya» (¬t) m c := by
  unfold account at *
  grind

theorem distinguish (t m c : Prop) (x : account «rebbi-yudan-b-pelaya» t m c) : (m ↔ c) ↔ t := by
  unfold account at *
  grind

def service (p : Person) (s f : Nat) := p=«nehemiah-from-emmaus» ∧ (s+22=f)

theorem discrepancy (s f : Nat) (x : service «nehemiah-from-emmaus» s f) : f≠s+20 ∧ f-(s+20)=2 := by
  unfold service at *
  grind

theorem reconcile (s f t : Nat) (x : service «nehemiah-from-emmaus» s f) (y : t+20=f) : s<t ∧ t=s+2 := by
  unfold service at *
  grind

end Talmud.GivingTaking
