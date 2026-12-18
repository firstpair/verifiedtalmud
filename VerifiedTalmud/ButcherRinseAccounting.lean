import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 113a:10. The Gemara reconciles Rav Huna’s abbreviated order with the longer sequence by a prior rinse at the butcher.
MODEL: Assume salting between the pre-rinse and final rinse. A rinse at either of two pre-salting stages counts but a later one cannot replace it.
-/
namespace Talmud.ButcherRinseAccounting
open Catalog

def test (v : Person) (b r f : Prop) := v=«rav-huna» ∧ ((b ∨ r) ∧ f)

def attribution10 : List String := ["אמר", "שמואל", "אין", "הבשר", "יוצא", "מידי", "דמו", "אלא", "א\"כ", "מולחו", "יפה", "יפה", "ומדיחו", "יפה", "יפה", "אתמר", "רב", "הונא", "אמר", "מולח", "ומדיח", "במתניתא", "תנא", "מדיח", "ומולח", "ומדיח", "ולא", "פליגי", "הא", "דחלליה", "בי", "טבחא", "הא", "דלא", "חלליה", "בי", "טבחא", "רב", "דימי", "מנהרדעא", "מלח", "ליה", "במילחא", "גללניתא", "ומנפיץ", "ליה"]

def participant (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((attribution10.drop 0).take 4 = ["אמר", "שמואל", "אין", "הבשר"]) else
  if p = «rav-dimi-of-nehardea» then decide ((attribution10.drop 37).take 3 = ["רב", "דימי", "מנהרדעא"]) else
  false

theorem criterion (b f : Prop) :
    (participant «shmuel-(amora)» = true ∧
     participant «rav-dimi-of-nehardea» = true) ∧
    (test «rav-huna» b True f ∧ ¬test «rav-huna» b False f ↔ f ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (b r f : Prop) (h : test «rav-huna» b r f) :
    (participant «shmuel-(amora)» = true ∧
     participant «rav-dimi-of-nehardea» = true) ∧
    (¬test «rav-huna» b False f ∧ ¬test «rav-huna» False r f ↔ False) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ButcherRinseAccounting
