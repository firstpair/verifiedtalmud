import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 5:4:7. Rabbi Elazar ben Yose identifies marks on the curtain in Rome with the Day of Atonement service.
MODEL: Assume a compliant service. A requirement entails actual contact but incidental contact remains possible. Track a positive identification of the marks as sufficient evidence of contact.
-/
namespace Talmud.CurtainContactEvidence
open Catalog

def test (v : Person) (i m c : Prop) := v=«rabbi-elazar-b-yose» ∧ ((i → c) ∧ (m → c))

theorem criterion (i c : Prop) :
    (test «rabbi-elazar-b-yose» i True c ∧ test «rabbi-elazar-b-yose» i False c) ↔ c := by
  simp [test] at * <;> grind

theorem boundary (i m c : Prop) (h : test «rabbi-elazar-b-yose» i m c) :
    (¬c → ¬i ∧ ¬m) ∧ (i → test «rabbi-elazar-b-yose» i (¬m) c) := by
  simp [test] at * <;> grind

end Talmud.CurtainContactEvidence
