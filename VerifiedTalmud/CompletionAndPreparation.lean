import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 42b:2-3. Yoḥanan’s phylactery blessings prompt a comparison between a preparatory act and completion of the commandment.
MODEL: Contrast the proposed completion test for a Jewish performer with a rival rule using disqualification of a non-Jewish performer. Treat this as the local argument.
-/
namespace Talmud.CompletionAndPreparation
open Catalog

def test (v : Person) (rival completion restricted : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (rival ∧ restricted ∨ ¬rival ∧ completion)

def attribution2 : List String := ["ובישראל", "א\"צ", "לברך", "דשלח", "רב", "חייא", "בריה", "דרב", "הונא", "משמיה", "דר'", "יוחנן", "על", "תפילין", "של", "יד", "אומר", "ברוך", "אשר", "קדשנו", "במצותיו", "וצונו", "להניח", "תפילין", "על", "תפילין", "של", "ראש", "אומר", "ברוך", "אשר", "קדשנו", "במצותיו", "וצונו", "על", "מצות", "תפילין", "ואילו", "לעשות", "תפילין", "לא", "מברך"]

def participant (p : Person) : Bool :=
  if p = «rav-hiyya-b-rav-huna» then decide ((attribution2.drop 4).take 5 = ["רב", "חייא", "בריה", "דרב", "הונא"]) else
  false

theorem criterion (c r : Prop) :
    (participant «rav-hiyya-b-rav-huna» = true) ∧
    ((test «rabbi-yochanan-b-napacha» True c r ↔ test «rabbi-yochanan-b-napacha» False c r) ↔ (c ↔ r)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (c r : Prop) :
    (participant «rav-hiyya-b-rav-huna» = true) ∧
    (test «rabbi-yochanan-b-napacha» False c r ∧ ¬test «rabbi-yochanan-b-napacha» True c r ∧ test «rabbi-yochanan-b-napacha» True r c ∧ ¬test «rabbi-yochanan-b-napacha» False r c ↔ c ∧ ¬r) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.CompletionAndPreparation
