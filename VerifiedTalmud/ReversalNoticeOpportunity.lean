import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 3b:11-12. Rabbi Akiva answers Ben Azzai by distinguishing possible notice at home from unavailable notice overseas.
MODEL: Analyze the force of the distinction, not a conclusive exemption. In the contrasted settings set possible notice to home only and actual hearing to imply opportunity. No claim about all travelers.
-/
namespace Talmud.ReversalNoticeOpportunity
open Catalog

def test (v w : Person) (h p a : Prop) := v=«rabbi-akiva» ∧ w=«shimon-b-azzai» ∧ ((p ↔ h) ∧ (a → p))

def attribution11 : List String := ["מתני׳", "הורו", "ב\"ד", "וידעו", "שטעו", "וחזרו", "בהן", "בין", "שהביאו", "כפרתן", "ובין", "שלא", "הביאו", "כפרתן", "והלך", "ועשה", "על", "פיהן", "ר'", "שמעון", "פוטר", "ור'", "אלעזר", "אומר", "ספק", "איזהו", "ספק", "ישב", "לו", "בתוך", "ביתו", "חייב", "הלך", "לו", "למדינת", "הים", "פטור"]

def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((attribution11.drop 18).take 2 = ["ר'", "שמעון"]) else
  if p = «rabbi-elazar-horayot-retraction» then decide ((attribution11.drop 21).take 2 = ["ור'", "אלעזר"]) else
  false

theorem criterion (h p : Prop) (q : test «rabbi-akiva» «shimon-b-azzai» h p True) :
    (participant «shimon-bar-yochai» = true ∧
     participant «rabbi-elazar-horayot-retraction» = true) ∧
    (h ∧ ¬test «rabbi-akiva» «shimon-b-azzai» False p False) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-akiva»,«shimon-b-azzai»] at * <;> grind

theorem boundary (h p : Prop) :
    (participant «shimon-bar-yochai» = true ∧
     participant «rabbi-elazar-horayot-retraction» = true) ∧
    (test «rabbi-akiva» «shimon-b-azzai» h p False ∧ ¬test «rabbi-akiva» «shimon-b-azzai» h p True ↔ ¬h ∧ ¬p) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-akiva»,«shimon-b-azzai»] at * <;> grind

end Talmud.ReversalNoticeOpportunity
