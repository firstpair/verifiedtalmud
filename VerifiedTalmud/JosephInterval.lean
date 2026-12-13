import VerifiedTalmud.Catalog
/-! 55b:2. Treat the age counts and the periods of abundance and famine as consecutive intervals in Levi’s example. This is a reconstruction of the argument, not a forecast about other dreams. -/
namespace Talmud.JosephInterval
open Catalog

def timeline (speaker subject : Person) (start office endYear : Nat) :=
  speaker = «rabbi-levi» ∧ subject = «joseph» ∧ start = 17 ∧ office = 30 ∧ endYear = office+7+2

theorem years (a b c : Nat) (h : timeline «rabbi-levi» «joseph» a b c) :
    b-a = 13 ∧ c-a = 22 ∧ c = 39 := by
  unfold timeline at h
  omega

theorem shortByFamine (a b c : Nat) (h : timeline «rabbi-levi» «joseph» a b c) :
    b+7-a < 22 ∧ c-(b+7) = 2 := by
  unfold timeline at h
  omega

theorem recover (a b c f : Nat) (h : timeline «rabbi-levi» «joseph» a b c) :
    b+7+f-a = 22 ↔ f = 2 := by
  unfold timeline at h
  omega

end Talmud.JosephInterval
