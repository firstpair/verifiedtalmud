import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3a:3–7. The description concerns two particular students. Preserve both kinship reports and keep the ability to learn distinct from speaking and from the separate reading about teaching. -/
namespace Talmud.SilentStudents
open Catalog

structure Student where
  speaks : Prop
  learned : Prop
def narrative (p elder : Person) (_grandchildren : Bool) (x y : Student) :=
  p = «rabi» ∧ elder = «rabbi-yohanan-b-gudgada» ∧
  ¬x.speaks ∧ ¬y.speaks ∧ x.learned ∧ y.learned
def attribution4 : List String := ["למימרא", "דכי", "לא", "משתעי", "לא", "גמר", "והא", "הנהו", "תרי", "אילמי", "דהוו", "בשבבותיה", "דרבי", "בני", "ברתיה", "דרבי", "יוחנן", "בן", "גודגדא", "ואמרי", "לה", "בני", "אחתיה", "דרבי", "יוחנן", "דכל", "אימת", "דהוה", "עייל", "רבי", "לבי", "מדרשא", "הוו", "עיילי", "ויתבי", "קמייהו", "ומניידי", "ברישייהו", "ומרחשין", "שפוותייהו"]
def attribution6 : List String := ["אמר", "מר", "זוטרא", "קרי", "ביה", "למען", "ילמדו", "רב", "אשי", "אמר", "ודאי", "למען", "ילמדו", "הוא", "דאי", "סלקא", "דעתך", "למען", "ילמדו", "וכיון", "דלא", "משתעי", "לא", "גמר", "וכיון", "דלא", "שמע", "לא", "גמר"]

def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((attribution4.drop 11).take 2 = ["בשבבותיה", "דרבי"]) else
  if p = «rabbi-yohanan-b-gudgada» then decide ((attribution4.drop 15).take 4 = ["דרבי", "יוחנן", "בן", "גודגדא"]) else
  if p = «mar-zutra» then decide ((attribution6.drop 1).take 2 = ["מר", "זוטרא"]) else
  if p = «rav-ashi» then decide ((attribution6.drop 7).take 2 = ["רב", "אשי"]) else
  false

theorem refutation (b : Bool) (x y : Student) (h : narrative «rabi» «rabbi-yohanan-b-gudgada» b x y) :
    (participant «rabi» = true ∧
     participant «rabbi-yohanan-b-gudgada» = true ∧
     participant «mar-zutra» = true ∧
     participant «rav-ashi» = true) ∧
    (¬(∀ s ∈ [x,y], s.learned → s.speaks)) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨_,_,u,_,v,_⟩ := h
  exact fun f => u (f x (by simp) v)
theorem both (b : Bool) (x y : Student) (h : narrative «rabi» «rabbi-yohanan-b-gudgada» b x y) (s : Student)
    (hs : s ∈ [x,y]) : s.learned ∧ ¬s.speaks := by
  simp at hs; rcases hs with rfl|rfl <;> unfold narrative at h <;> grind
theorem noConverse : (participant «rabi» = true ∧
     participant «rabbi-yohanan-b-gudgada» = true ∧
     participant «mar-zutra» = true ∧
     participant «rav-ashi» = true) ∧
    (∃ s : Student, ¬s.speaks ∧ ¬s.learned) := by
  refine ⟨by decide, ?_⟩
  exact ⟨⟨False,False⟩,id,id⟩

end Talmud.SilentStudents
