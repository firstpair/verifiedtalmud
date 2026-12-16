import VerifiedTalmud.Catalog
/-! 64a:10. Compare presentation alone with membership in the qualifying mixture of the discussion. Represent these as mutually exclusive alternatives. The isolated case fails independently of the second flag, while the expressly contrasted mixed case succeeds. -/
namespace Talmud.RavsReadingOfAcceptanceInAMixture
open Catalog

def words : List String := ["ורב", "ההוא", "בהם", "בעינייהו", "הוא", "דלא", "מירצו", "הא", "ע\"י", "תערובות", "מירצו"]

abbrev accepted112 (alone mixture : Bool) := !alone && mixture

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ורב"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 7 = ["ורב", "ההוא", "בהם", "בעינייהו", "הוא", "דלא", "מירצו"] ∧
     (words.drop 7).take 4 = ["הא", "ע\"י", "תערובות", "מירצו"]) ∧
    (accepted112 a (!a) = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 3).take 4 = ["בעינייהו", "הוא", "דלא", "מירצו"] ∧
     (words.drop 8).take 3 = ["ע\"י", "תערובות", "מירצו"]) ∧
    (accepted112 true m = false ∧ accepted112 false true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RavsReadingOfAcceptanceInAMixture
