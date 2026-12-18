import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 42b:10. Rav Ashi treats chicks still dependent on their mother like eggs in both tree cases.
MODEL: Compare the unqualified chick distinction to the dependence restriction. Test only the permission concerning the offspring.
-/
namespace Talmud.DependentChicksException
open Catalog

def test (v : Person) (c d s : Prop) := v=«rav-ashi» ∧ (c ∧ (s → ¬d))

def attribution10 : List String := ["א\"ל", "רבי", "יעקב", "לרבי", "ירמיה", "בר", "תחליפא", "אסברה", "לך", "באפרוחין", "כאן", "וכאן", "מותרין", "בביצים", "כאן", "וכאן", "אסורין", "אמר", "רב", "אשי", "ואפרוחין", "שצריכין", "לאמן", "כביצים", "דמו:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-meilah-14a» then decide ((attribution10.drop 1).take 2 = ["רבי", "יעקב"]) else
  if p = «rav-yirmeyah-b-tahlifa» then decide ((attribution10.drop 3).take 4 = ["לרבי", "ירמיה", "בר", "תחליפא"]) else
  false

theorem criterion (c d : Prop) :
    (participant «rabbi-yaakov-meilah-14a» = true ∧
     participant «rav-yirmeyah-b-tahlifa» = true) ∧
    (test «rav-ashi» c d False ∧ ¬test «rav-ashi» c d True ↔ c ∧ d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (c d : Prop) (q : test «rav-ashi» c d True) :
    (participant «rabbi-yaakov-meilah-14a» = true ∧
     participant «rav-yirmeyah-b-tahlifa» = true) ∧
    (test «rav-ashi» c (¬d) False ∧ ¬test «rav-ashi» c (¬d) True ∧ ¬test «rav-ashi» (¬c) d False) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.DependentChicksException
