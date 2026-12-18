import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 47a:19-21. Rav Pappa proposes an analogy to the Levite case and Rabbah points to loss of priestly status.
MODEL: For the case discussed compare retaining maternal standing as a necessary basis of the exemption with transferring the Levite exemption unconditionally. Preserve the distinction between support and a complete ruling.
-/
namespace Talmud.RedemptionAnalogyLimit
open Catalog

def test (v w : Person) (l p k : Prop) := v=«rav-pappa» ∧ w=«rabbah-b-nachmani» ∧ (l ∧ ¬p ∧ (k → p))

def attribution19 : List String := ["אלא", "דאיעבר", "מעובד", "כוכבים", "כהנת", "פטורה", "והאמר", "רב", "פפא", "בדיק", "לן", "רבה", "כהנת", "שנתעברה", "מעובד", "כוכבים", "מהו", "ואמינא", "ליה", "לאו", "היינו", "דרב", "אדא", "בר", "אהבה", "דאמר", "לויה", "שילדה", "בנה", "פטור", "מחמש", "סלעים"]

def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((attribution19.drop 21).take 4 = ["דרב", "אדא", "בר", "אהבה"]) else
  false

theorem criterion (l p k : Prop) (h : test «rav-pappa» «rabbah-b-nachmani» l p k) :
    (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    (¬(l → k) ∧ ¬k) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-pappa»,«rabbah-b-nachmani»] at * <;> grind

theorem boundary (l k : Prop) (h : l) :
    (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((∃ p : Prop, test «rav-pappa» «rabbah-b-nachmani» l p k) ↔ ¬k) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨x,q⟩
    simp [test] at * <;> grind
  · intro h
    refine ⟨False,?_⟩
    simp [test] at * <;> grind

end Talmud.RedemptionAnalogyLimit
