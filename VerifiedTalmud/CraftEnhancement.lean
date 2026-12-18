import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CraftEnhancement
open Catalog

/- SOURCE: Bava Kamma 98b:16–19.
MODELING: Use the English explanation of the wood-value recovery. Compare only the added value at stake in Asi’s distinction, leaving his identity open. -/

def assessment (materials : Nat) (gain : Nat) (due : Nat) (existing : Prop) := (existing ∧ due=materials+gain) ∨ (¬existing ∧ due=materials)

def attribution16 : List String := ["גמ׳", "אמר", "רב", "אסי", "לא", "שנו", "אלא", "שנתן", "לחרש", "שידה", "תיבה", "ומגדל", "לנעץ", "בהן", "מסמר", "ונעץ", "בהן", "מסמר", "ושיברן", "אבל", "נתן", "לחרש", "עצים", "לעשות", "שידה", "תיבה", "ומגדל", "ועשה", "מהן", "שידה", "תיבה", "ומגדל", "ושיברן", "פטור"]

def participant (p : Person) : Bool :=
  if p = «rav-asi-bk98b» then decide ((attribution16.drop 2).take 2 = ["רב", "אסי"]) else
  false

theorem distinctiveAmount (materials : Nat) (gain : Nat) (due : Nat) (existing : Prop) : (participant «rav-asi-bk98b» = true) ∧
    (assessment materials gain due existing → (due=materials+gain ↔ existing ∨ gain=0)) := by
  refine ⟨by decide, ?_⟩
  unfold assessment at *
  grind

theorem shortfall (materials : Nat) (gain : Nat) (due : Nat) (existing : Prop) : (participant «rav-asi-bk98b» = true) ∧
    (assessment materials gain due existing → ¬existing → materials+gain-due=gain) := by
  refine ⟨by decide, ?_⟩
  unfold assessment at *
  grind

end Talmud.CraftEnhancement
