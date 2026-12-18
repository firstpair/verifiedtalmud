import VerifiedTalmud.Catalog
/-! 64b:3. Hold the other requirements fixed. The first verse names Molekh and the comparison imports the condition of fire. The second passage names fire and receives the restriction to Molekh. This is the interpretation in this baraita alone. -/
namespace Talmud.TheReciprocalReadingOfTheTwoPassages
open Catalog

def words : List String := ["מסר", "והעביר", "למולך", "ולא", "באש", "יכול", "יהא", "חייב", "נאמר", "כאן", "להעביר", "ונאמר", "להלן", "(דברים", "יח,", "י)", "לא", "ימצא", "בך", "מעביר", "בנו", "ובתו", "באש", "מה", "להלן", "באש", "אף", "כאן", "באש", "ומה", "כאן", "מולך", "אף", "להלן", "מולך"]

abbrev first1539 (m f : Bool) := m && f
abbrev second1539 (m f : Bool) := f && m

theorem textualCase (m f : Bool) :
    ((words.drop 23).take 6 = ["מה", "להלן", "באש", "אף", "כאן", "באש"]) ∧
    (first1539 m f ≠ m ↔ m = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

theorem consequence (m f : Bool) :
    ((words.drop 23).take 12 = ["מה", "להלן", "באש", "אף", "כאן", "באש", "ומה", "כאן", "מולך", "אף", "להלן", "מולך"]) ∧
    (second1539 m f = first1539 m f ∧ (second1539 m f ≠ f ↔ f = true ∧ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

end Talmud.TheReciprocalReadingOfTheTwoPassages
