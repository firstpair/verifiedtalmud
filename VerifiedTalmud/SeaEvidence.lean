import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 115a:11-12. Rabbi’s permission after the shipwreck is challenged as proof from a single witness. The reply adds recovery of the bodies.
MODEL: Hold witness grouping fixed and compare sinking alone with a stronger account. Recovery is a proposed necessity here, not a sufficiency rule.
-/
namespace Talmud.SeaEvidence
open Catalog

def test (v : Person) (permitted recovered : Prop) := v=«rabi» ∧ (permitted → recovered)

def attribution11 : List String := ["ת\"ש", "מעשה", "בשני", "תלמידי", "חכמים", "שהיו", "באין", "עם", "אבא", "יוסי", "בן", "סימאי", "בספינה", "וטבעה", "והשיא", "רבי", "נשותיהן", "ע\"פ", "נשים", "והא", "מים", "כמלחמה", "דמו", "ונשים", "אפי'", "מאה", "כעד", "א'", "דמו", "וקתני", "השיא"]

def participant (p : Person) : Bool :=
  if p = «yose-b-simai» then decide ((attribution11.drop 8).take 4 = ["אבא", "יוסי", "בן", "סימאי"]) else
  false

theorem inference (p r : Prop) (h : test «rabi» p r) (k : p) :
    (participant «yose-b-simai» = true) ∧
    (r ∧ ¬test «rabi» p False) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem converse :
    (participant «yose-b-simai» = true) ∧
    (test «rabi» False True ∧ test «rabi» True True) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.SeaEvidence
