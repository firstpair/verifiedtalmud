import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 13:5:3. Two versions locate Admon’s objection differently. Follow the Hebrew רבן גמליאל, despite the English expansion.
MODEL: Restrict to a paternal pledge in her presence or her own pledge relying on her father.
-/
namespace Talmud.PromiseVariants
open Catalog

def demand (v : Person) (later personal : Bool) :=
  v=«admon» ∧ personal=later

theorem opposite (p : Bool) :
    demand «admon» false p ↔ ¬demand «admon» true p := by
  cases p <;> simp [demand]

theorem identify (a b p : Bool) :
    (demand «admon» a p ↔ demand «admon» b p) ↔ a=b := by
  cases a <;> cases b <;> cases p <;> simp [demand]

def supports (v : Person) (version personal : Bool) :=
  v=«rabban-gamliel» ∧ demand «admon» version personal

theorem endorsement (p : Bool) :
    ¬(supports «rabban-gamliel» true p ∧ supports «rabban-gamliel» false p) := by
  cases p <;> simp [supports,demand]

end Talmud.PromiseVariants
