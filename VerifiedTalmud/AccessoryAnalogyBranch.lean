import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 52a:16-18. The proposed analysis of accessories narrows the live question to Rabbi Yishmael’s immediate prohibition for an Israelite’s object.
MODEL: Compare deriving status from other accessories with deriving it from the primary object, assuming the two shared cases require actual use. This framing is a proposal.
-/
namespace Talmud.AccessoryAnalogyBranch
open Catalog

def test (v : Person) (i j u : Prop) := v=«rabbi-yishmael-b-elisha» ∧ (u ∨ i ∧ j) ∨ v=«rabbi-akiva» ∧ u

def attribution16 : List String := ["בעי", "רב", "המנונא", "ריתך", "כלי", "לעבודת", "כוכבים", "מהו", "עבודת", "כוכבים", "דמאן", "אילימא", "עבודת", "כוכבים", "דעובד", "כוכבים", "בין", "לר'", "ישמעאל", "ובין", "לר\"ע", "משמשי", "עבודת", "כוכבים", "הן", "ומשמשי", "עבודת", "כוכבים", "אין", "אסורין", "עד", "שיעבדו", "ואלא", "עבודת", "כוכבים", "דישראל"]

def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((attribution16.drop 1).take 2 = ["רב", "המנונא"]) else
  if p = «rabbi-akiva» then decide ((attribution16.drop 20).take 1 = ["לר\"ע"]) else
  false

theorem criterion (i u : Prop) :
    (participant «rav-hamnuna-unspecified-bavli» = true ∧
     participant «rabbi-akiva» = true) ∧
    (test «rabbi-yishmael-b-elisha» i True u ∧ ¬test «rabbi-yishmael-b-elisha» i False u ↔ i ∧ ¬u) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (i j u : Prop) :
    (participant «rav-hamnuna-unspecified-bavli» = true ∧
     participant «rabbi-akiva» = true) ∧
    (test «rabbi-yishmael-b-elisha» i j u ∧ ¬test «rabbi-akiva» i j u ↔ i ∧ j ∧ ¬u) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.AccessoryAnalogyBranch
