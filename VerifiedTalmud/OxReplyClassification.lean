import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 4:1:21. Rabbi and Rabbi Yohanan differ over an utterance oath in the reply to a demand for the ox.
MODEL: Compare Rabbi’s utterance liability with the proposed exemption based on a duty to appease. The flag t limits that duty to truthful statements. The contested denial is assumed false. No ruling about the relative is deduced.
-/
namespace Talmud.OxReplyClassification
open Catalog

def test (v w : Person) (d t l : Prop) := v=«rabi» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((l ↔ ¬(d ∧ ¬t)))

theorem criterion (d t : Prop) :
    test «rabi» «rabbi-yochanan-b-napacha» d t False ↔ d ∧ ¬t := by
  simp [test,«rabi»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (d l : Prop) :
    test «rabi» «rabbi-yochanan-b-napacha» d True l ∧ ¬test «rabi» «rabbi-yochanan-b-napacha» d False l ↔ d ∧ l := by
  simp [test,«rabi»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.OxReplyClassification
