import VerifiedTalmud.Catalog
/-! 81b:7. Use natural numbers for people. The baraita rules out even a single distant observer who knows. The objection contrasts Rabbi Elazar’s apparent personal test with the universal test. Let only person one know and take person zero as the subject. -/
namespace Talmud.WhoseKnowledgeExcludesHiddenImpurity
open Catalog

def words : List String := ["מיתיבי", "אי", "זהו", "טומאת", "התהום", "כל", "שלא", "הכיר", "בה", "אחד", "בסוף", "העולם", "הכיר", "בה", "אחד", "בסוף", "העולם", "אין", "זה", "טומאת", "התהום", "לר\"א", "דאמר", "במחוורת", "עליו", "עד", "דידע", "הוא"]

abbrev hidden (knows : Nat → Prop) := ¬ ∃ person, knows person

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 21).take 1 = ["לר\"א"]) else
  false

theorem textualCase (knows : Nat → Prop) (subject : Nat) (h : hidden knows) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 5).take 7 = ["כל", "שלא", "הכיר", "בה", "אחד", "בסוף", "העולם"]) ∧
    (¬ knows subject) := by
  refine ⟨by decide, ?_⟩
  exact fun k => h ⟨subject, k⟩

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 12).take 9 = ["הכיר", "בה", "אחד", "בסוף", "העולם", "אין", "זה", "טומאת", "התהום"] ∧
     (words.drop 21).take 7 = ["לר\"א", "דאמר", "במחוורת", "עליו", "עד", "דידע", "הוא"]) ∧
    (∃ knows : Nat → Prop, ¬ knows 0 ∧ ¬ hidden knows) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun n => n = 1, by decide, fun h => h ⟨1, rfl⟩⟩

end Talmud.WhoseKnowledgeExcludesHiddenImpurity
