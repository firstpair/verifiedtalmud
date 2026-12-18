import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CrownProcession
open Catalog

/- SOURCE: Sotah 13a:4–5.
MODELING: Jacob’s procession. Treat Joseph’s already displayed crown as included in the reported thirty-six. Distinguish the alternative supplementary count. -/

def display (p : Person) (initial : Nat) (added : Nat) (total : Nat) := p=«joseph» ∧ initial=1 ∧ total=36 ∧ total=initial+added

def attribution4 : List String := ["דכתיב", "(בראשית", "נ,", "י)", "ויבאו", "עד", "גורן", "האטד", "וכי", "גורן", "יש", "לו", "לאטד", "א\"ר", "אבהו", "מלמד", "שהקיפוהו", "כתרים", "לארונו", "של", "יעקב", "כגורן", "זה", "שמקיפים", "לו", "אטד", "שבאו", "בני", "עשו", "ובני", "ישמעאל", "ובני", "קטורה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution4.drop 14).take 1 = ["אבהו"]) else
  if p = «jacob» then decide ((attribution4.drop 20).take 1 = ["יעקב"]) else
  if p = «esau» then decide ((attribution4.drop 28).take 1 = ["עשו"]) else
  if p = «ishmael» then decide ((attribution4.drop 30).take 1 = ["ישמעאל"]) else
  if p = «keturah» then decide ((attribution4.drop 32).take 1 = ["קטורה"]) else
  false

theorem additionalHonors (initial : Nat) (added : Nat) (total : Nat) : (participant «rabbi-abahu» = true ∧
     participant «jacob» = true ∧
     participant «esau» = true ∧
     participant «ishmael» = true ∧
     participant «keturah» = true) ∧
    (display «joseph» initial added total → added=35) := by
  refine ⟨by decide, ?_⟩
  unfold display at *
  grind

theorem alternativeCount (initial : Nat) (added : Nat) (total : Nat) : (participant «rabbi-abahu» = true ∧
     participant «jacob» = true ∧
     participant «esau» = true ∧
     participant «ishmael» = true ∧
     participant «keturah» = true) ∧
    (display «joseph» initial added total → initial+36=total+1) := by
  refine ⟨by decide, ?_⟩
  unfold display at *
  grind

end Talmud.CrownProcession
