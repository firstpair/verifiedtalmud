import VerifiedTalmud.Catalog
/-! 28b:14. The interpretation places one who studies halakhot immediately before the phrase crown of Torah. Model the specific case of taking personal service from a student of halakhot. The warning as interpreted here requires both features. -/
namespace Talmud.ReishLakishOnUsingTheCrown
open Catalog

def words : List String := ["תנן", "התם", "ודאשתמש", "בתגא", "חלף", "תני", "ריש", "לקיש", "זה", "המשתמש", "במי", "ששונה", "הלכות", "כתרה", "של", "תורה"]

abbrev student147 := (words.drop 10).take 3
abbrev crown147 := words.drop 13
abbrev use147 (serves studies : Bool) := serves && studies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 3 = ["ודאשתמש", "בתגא", "חלף"] ∧
     (words.drop 5).take 3 = ["תני", "ריש", "לקיש"] ∧
     (words.drop 13).take 3 = ["כתרה", "של", "תורה"]) ∧
    (student147 = ["במי","ששונה","הלכות"] ∧ crown147 = ["כתרה","של","תורה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s h : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 5 = ["זה", "המשתמש", "במי", "ששונה", "הלכות"]) ∧
    (use147 s h = false ↔ s = false ∨ h = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

end Talmud.ReishLakishOnUsingTheCrown
