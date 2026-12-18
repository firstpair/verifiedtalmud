import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 3b:15-20. Rabbi Yoḥanan cites the shared prohibition, while Reish Lakish requires at least a minor action.
MODEL: Hold the separate sanction texts fixed and compare their reasons to omit a separate offering. Vary the two features solely to test the explanations.
-/
namespace Talmud.DistinctOffenses
open Catalog

def test (v : Person) (shared action : Prop) := if v=«rabbi-yochanan-b-napacha» then shared else ¬action

def attribution19 : List String := ["ור'", "יוחנן", "מ\"ט", "לא", "אמר", "כר\"ל", "קסבר", "מאן", "תנא", "כריתות", "ר\"ע", "היא", "דאמר", "לא", "בעינן", "מעשה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((attribution19.drop 10).take 2 = ["ר\"ע", "היא"]) else
  false

theorem both (s a : Prop) :
    (participant «rabbi-akiva» = true) ∧
    ((test «rabbi-yochanan-b-napacha» s a ∧ test «rabbi-shimon-b-lakish» s a) ↔ s ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem dispute (s a : Prop) :
    (participant «rabbi-akiva» = true) ∧
    (¬(test «rabbi-yochanan-b-napacha» s a ↔ test «rabbi-shimon-b-lakish» s a) ↔ (s ↔ a)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.DistinctOffenses
