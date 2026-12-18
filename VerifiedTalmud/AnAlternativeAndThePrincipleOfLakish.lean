import VerifiedTalmud.Catalog
/-! 41a:5. Assume no explicit exception. If either alternative fulfills the obligation without conflict, the principle blocks permission for the otherwise prohibited method. Given permission from the preceding argument, neither proposed alternative can satisfy the obligation on this reading. -/
namespace Talmud.AnAlternativeAndThePrincipleOfLakish
open Catalog

def words : List String := ["אי", "סלקא", "דעתך", "כי", "עביד", "במלקט", "וברהיטני", "מצוה", "קעביד", "מדלא", "כתב", "תער", "כר\"ל"]

abbrev compatible1446 (alternative permitted : Bool) := !alternative || !permitted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 1 = ["כר\"ל"]) else
  false

theorem textualCase (a b p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 9 = ["אי", "סלקא", "דעתך", "כי", "עביד", "במלקט", "וברהיטני", "מצוה", "קעביד"] ∧
     (words.drop 9).take 4 = ["מדלא", "כתב", "תער", "כר\"ל"]) ∧
    (compatible1446 (a || b) p = false ↔ (a = true ∨ b = true) ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 4 = ["מדלא", "כתב", "תער", "כר\"ל"]) ∧
    (compatible1446 (a || b) true = true ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AnAlternativeAndThePrincipleOfLakish
