import VerifiedTalmud.Catalog
/-! 76b:2–4. Apply the same distinction to the two different prerequisites in Elazar’s objections. Readiness is a separate assumption. Assume neither act has yet occurred. The first case requires readiness for sprinkling, the second readiness for redemption. -/
namespace Talmud.PendingSprinklingAndPendingRedemption
open Catalog

def paragraph2 : List String := ["תהי", "בה", "רבי", "אלעזר", "לר'", "יוחנן", "שחיטה", "מתרת", "והלא", "זריקה", "מתרת"]
def paragraph3 : List String := ["לריש", "לקיש", "שחיטה", "מתרת", "והלא", "פדייה", "מתרת"]
def paragraph4 : List String := ["אישתמיטתיה", "הא", "דרבי", "שמעון", "כל", "העומד", "לזרוק", "כזרוק", "דמי", "וכל", "העומד", "לפדות", "כפדוי", "דמי"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev treatedDone (actual ready : Bool) := actual || ready

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 2 = ["רבי", "אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["לר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 11).take 2 = ["לריש", "לקיש"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 20).take 2 = ["דרבי", "שמעון"]) else
  false

theorem textualCase (a r : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 11 = ["תהי", "בה", "רבי", "אלעזר", "לר'", "יוחנן", "שחיטה", "מתרת", "והלא", "זריקה", "מתרת"] ∧
     (words.drop 11).take 7 = ["לריש", "לקיש", "שחיטה", "מתרת", "והלא", "פדייה", "מתרת"] ∧
     (words.drop 22).take 5 = ["כל", "העומד", "לזרוק", "כזרוק", "דמי"]) ∧
    (treatedDone a r ≠ a ↔ a = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem consequence (s r : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 10 = ["כל", "העומד", "לזרוק", "כזרוק", "דמי", "וכל", "העומד", "לפדות", "כפדוי", "דמי"]) ∧
    ((treatedDone false s = true ∧ treatedDone false r = true) ↔ s = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.PendingSprinklingAndPendingRedemption
