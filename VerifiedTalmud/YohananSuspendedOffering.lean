import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3b:22–23. Represent a requirement by true. The statement about disagreement alone allows both assignments, before considering the analogy. Use the analogy as a premise for the first position. The disagreement then fixes the second position. -/
namespace Talmud.YohananSuspendedOffering
open Catalog

def paragraph22 : List String := ["תני", "ר\"מ", "מחייב", "ור\"ש", "פוטר", "ר\"א", "אומר", "ספק", "משום", "סומכוס", "אמרו", "תלוי", "אמר", "ר'", "יוחנן", "אשם", "תלוי", "איכא", "בינייהו"]
def paragraph23 : List String := ["א\"ר", "זירא", "משל", "דר\"א", "למה", "הדבר", "דומה", "לאדם", "שאכל", "ספק", "חלב", "ספק", "שומן", "ונודע", "לו", "שמביא", "אשם"]

def words : List String := paragraph22 ++ paragraph23
abbrev differs (a b : Bool) := a ≠ b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 1 = ["יוחנן"]) else
  if p = «sumkhos» then decide ((words.drop 9).take 1 = ["סומכוס"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((paragraph22.drop 1).take 1 = ["ר\"מ"]) else
  if p = «shimon-bar-yochai» then decide ((paragraph22.drop 3).take 1 = ["ור\"ש"]) else
  if p = «rabbi-elazar-horayot-retraction» then decide ((paragraph22.drop 5).take 1 = ["ר\"א"]) else
  if p = «rav-zera» then decide ((paragraph23.drop 1).take 1 = ["זירא"]) else
  false

theorem textualCase (a b : Bool) :
    (participant «rabbi-meir» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-elazar-horayot-retraction» = true ∧
     participant «rav-zera» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 8).take 4 = ["משום", "סומכוס", "אמרו", "תלוי"] ∧
     (words.drop 12).take 7 = ["אמר", "ר'", "יוחנן", "אשם", "תלוי", "איכא", "בינייהו"]) ∧
    (differs a b ↔ ((a = true ∧ b = false) ∨ (a = false ∧ b = true)))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (participant «rabbi-meir» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-elazar-horayot-retraction» = true ∧
     participant «rav-zera» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 15).take 4 = ["אשם", "תלוי", "איכא", "בינייהו"] ∧
     (words.drop 21).take 2 = ["משל", "דר\"א"] ∧
     (words.drop 34).take 2 = ["שמביא", "אשם"]) ∧
    ((differs a b ∧ a = true) ↔ (a = true ∧ b = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YohananSuspendedOffering
