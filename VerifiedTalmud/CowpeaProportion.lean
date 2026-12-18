import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 30b:14-15. Yose ben Kippar reports Shimon Shezuri’s separate-year rule and mixing procedure.
MODEL: Ideal proportional sampling of old and new seed. Use one tenth for a single tithe, without asserting physical uniformity from mixing.
-/
namespace Talmud.CowpeaProportion
open Catalog

def proper (v : Person) (old newCrop a b : Nat) :=
  v=«rabbi-shimon-shezuri» ∧ 10*a=old ∧ 10*b=newCrop

def attribution14 : List String := ["אלא", "אהא", "רבי", "יוסי", "בן", "כיפר", "אומר", "משום", "ר\"ש", "שזורי", "פול", "המצרי", "שזרעו", "לזרע", "מקצתו", "השריש", "לפני", "ר\"ה", "ומקצתו", "אחר", "ר\"ה", "אין", "תורמין", "מזה", "על", "זה", "לפי", "שאין", "תורמין", "ומעשרין", "לא", "מן", "החדש", "על", "הישן", "ולא", "מן", "הישן", "על", "החדש"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-kippar» then decide ((attribution14.drop 2).take 4 = ["רבי", "יוסי", "בן", "כיפר"]) else
  false

theorem sufficiency (o n a b : Nat) (h : 10*(a+b)=o+n) :
    (participant «rabbi-yose-b-kippar» = true) ∧
    (proper «rabbi-shimon-shezuri» o n a b ↔ 10*a=o) := by
  refine ⟨by decide, ?_⟩
  simp [proper]; omega

theorem counter (a b : Nat) (h : 0<b) :
    (participant «rabbi-yose-b-kippar» = true) ∧
    (∃ u w, u+w=a+b ∧ ¬proper «rabbi-shimon-shezuri» (10*a) (10*b) u w) := by
  refine ⟨by decide, ?_⟩
  exact ⟨a+1,b-1,by omega,by simp [proper]; omega⟩

end Talmud.CowpeaProportion
