import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NorthAlternatives
open Catalog
set_option autoImplicit false

def north (p : Person) (n : Nat) := n=0 ∨ p=«rabbi-elazar-b-shimon» ∧ n=1

def attribution9 : List String := ["דתניא", "איזהו", "צפון", "מקיר", "מזבח", "צפוני", "ועד", "כותל", "עזרה", "צפוני", "וכנגד", "כל", "המזבח", "כולו", "צפון", "דברי", "רבי", "יוסי", "ברבי", "יהודה", "רבי", "אלעזר", "ברבי", "שמעון", "מוסיף", "אף", "בין", "האולם", "ולמזבח", "רבי", "מוסיף", "אף", "מקום", "דריסת", "רגלי", "הכהנים", "ומקום", "דריסת", "רגלי", "ישראל", "אבל", "מן", "החליפות", "ולפנים", "הכל", "מודים", "שפסול"]

def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((attribution9.drop 29).take 2 = ["רבי", "מוסיף"]) else
  false

theorem extension (n : Nat) : (participant «rabi» = true) ∧
    ((north «rabbi-elazar-b-shimon» n ∧ ¬north «rabbi-yose-b-yehudah» n) ↔ n=1) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-elazar-b-shimon» ≠ «rabbi-yose-b-yehudah» := by decide
  unfold north at *
  grind

theorem compatible (n : Nat) (h : north «rabbi-elazar-b-shimon» n) : (participant «rabi» = true) ∧
    (n≤2 ∧ n≠3) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-elazar-b-shimon» ≠ «rabbi-yose-b-yehudah» := by decide
  unfold north at *
  grind

end Talmud.NorthAlternatives
