import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ThresholdRuin
open Catalog
set_option autoImplicit false

def begins (p : Person) (g a b : Nat) := p=«rav-ashi» ∧ (g≤a ∧ g≤b)

def attribution17 : List String := ["מאי", "כי", "ארזה", "ערה", "אמר", "ר'", "יצחק", "בית", "המסובך", "בארזים", "עיר", "הוא", "אלא", "אפי'", "בית", "המסובך", "בארזים", "מתרועע", "אמר", "רב", "אשי", "שמע", "מינה", "כי", "מתחיל", "חורבא", "בסיפא", "מתחיל", "שנאמר", "חרב", "בסף", "ואיבעית", "אימא", "מהכא", "(ישעיהו", "כד,", "יב)", "ושאיה", "יוכת", "שער", "אמר", "מר", "בר", "רב", "אשי", "לדידי", "חזי", "ליה", "ומנגח", "כי", "תורא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((attribution17.drop 5).take 2 = ["ר'", "יצחק"]) else
  if p = «isaiah» then decide ((attribution17.drop 34).take 1 = ["(ישעיהו"]) else
  if p = «mar-b-rav-ashi» then decide ((attribution17.drop 41).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem either (g a b t : Nat) (h : begins «rav-ashi» g a b) (k : a≤t ∨ b≤t) : (participant «rabbi-yitzhak» = true ∧
     participant «isaiah» = true ∧
     participant «mar-b-rav-ashi» = true) ∧
    (g≤t) := by
  refine ⟨by decide, ?_⟩
  unfold begins at *
  grind

theorem first (g a b : Nat) (h : begins «rav-ashi» g a b) (k : a<b) : (participant «rabbi-yitzhak» = true ∧
     participant «isaiah» = true ∧
     participant «mar-b-rav-ashi» = true) ∧
    (g<b ∧ ¬ begins «rav-ashi» b g a) := by
  refine ⟨by decide, ?_⟩
  unfold begins at *
  grind

end Talmud.ThresholdRuin
