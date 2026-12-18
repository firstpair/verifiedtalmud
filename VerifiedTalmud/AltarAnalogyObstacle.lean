import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 21a:13-19. Rabbi Yishmael’s textual comparison answers the second-tithe question, and Rav Ashi identifies the shared altar feature.
MODEL: Compare two proposed routes to the Temple condition. Assume common destination and let a missing altar connection block only the common-feature inference.
-/
namespace Talmud.AltarAnalogyObstacle
open Catalog

def test (v : Person) (a x : Prop) := v=«rabbi-yishmael-b-elisha» ∧ x ∨ v=«rav-ashi» ∧ a

def attribution13 : List String := ["דתניא", "ר'", "יוסי", "אומר", "ג'", "דברים", "משום", "ג'", "זקנים", "רבי", "ישמעאל", "אומר", "יכול", "יעלה", "אדם", "מעשר", "שני", "בזמן", "הזה", "ויאכלנו", "בירושלים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((attribution13.drop 1).take 2 = ["ר'", "יוסי"]) else
  false

theorem criterion (a x : Prop) :
    (participant «rabbi-yose-b-chalafta» = true) ∧
    (test «rabbi-yishmael-b-elisha» a x ∧ ¬test «rav-ashi» a x ↔ x ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yishmael-b-elisha»,«rav-ashi»] at * <;> grind

theorem boundary (a x : Prop) (h : test «rabbi-yishmael-b-elisha» a x ∨ test «rav-ashi» a x) :
    (participant «rabbi-yose-b-chalafta» = true) ∧
    ((test «rabbi-yishmael-b-elisha» a x ↔ test «rav-ashi» a x) ↔ a ∧ x) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yishmael-b-elisha»,«rav-ashi»] at * <;> grind

end Talmud.AltarAnalogyObstacle
