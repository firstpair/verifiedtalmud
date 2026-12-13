import VerifiedTalmud.Catalog

namespace Talmud.TableBenedictions
open Catalog
set_option autoImplicit false

def recitations (p : Person) (guests rounds : Nat) :=
  if p = «shimon-b-zoma» then guests * rounds else rounds

theorem added (guests rounds : Nat) :
    recitations «shimon-b-zoma» (guests+1) rounds = rounds + guests*rounds := by
  simp [recitations,Nat.add_mul,Nat.add_comm]

theorem compare (guests rounds : Nat) :
    recitations «shimon-b-zoma» (guests+1) rounds = rounds ↔
      guests=0 ∨ rounds=0 := by
  rw [added]
  simp [Nat.mul_eq_zero]

end Talmud.TableBenedictions
