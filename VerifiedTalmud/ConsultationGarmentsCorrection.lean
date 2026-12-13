import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 1:1:25. Rabbi Yonah corrects a report about Rabbi Yohanan from service to consultation.
MODEL: Compare consultation in eight garments with service in eight or four under the cited Sages’ restriction. No identity inferred for the transmitter called Hiyya.
-/
namespace Talmud.ConsultationGarmentsCorrection
open Catalog

def test (v w : Person) (c e f : Prop) := v=«rabbi-yonah» ∧ w=«rabbi-yochanan-b-napacha» ∧ (c ∧ ¬e ∧ ¬f)

theorem criterion (c e f : Prop) (h : test «rabbi-yonah» «rabbi-yochanan-b-napacha» c e f) :
    ¬(c → e ∨ f) ∧ (e ↔ f) := by
  simp [test,«rabbi-yonah»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (c e f : Prop) (h : test «rabbi-yonah» «rabbi-yochanan-b-napacha» c e f) (p : Prop) :
    (c → e ∨ f ∨ p) ↔ p := by
  simp [test,«rabbi-yonah»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.ConsultationGarmentsCorrection
