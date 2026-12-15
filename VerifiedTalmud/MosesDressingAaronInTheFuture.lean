import VerifiedTalmud.Catalog
/-! 5b:7. The first flag says the question concerns only what was, the second that it bears on the future. What was, was; the question matters only for the future, when Aaron and his sons will come with Moses. The function gives the one who dresses a person in the vestments: Moses dresses Aaron, and no one is said to dress Moses. -/
namespace Talmud.MosesDressingAaronInTheFuture
open Catalog

def words : List String := ["כיצד", "הלבישן", "כיצד", "הלבישן", "מאי", "דהוה", "הוה", "אלא", "כיצד", "מלבישן", "לעתיד", "לבוא", "לעתיד", "לבוא", "נמי", "לכשיבואו", "אהרן", "ובניו", "ומשה", "עמהם"]

abbrev practical (past future : Bool) : Bool := future && !past
abbrev dresser (p : Person) : Option Person := if p = «aaron» then some «moses» else none

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 16).take 1 = ["אהרן"]) else
  if p = «moses» then decide ((words.drop 18).take 1 = ["ומשה"]) else
  false

theorem textualCase (p f : Bool) :
    (inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     (words.drop 2).take 5 = ["כיצד", "הלבישן", "מאי", "דהוה", "הוה"]) ∧
    (practical p f = true ↔ p = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

theorem consequence  :
    (inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     (words.drop 15).take 5 = ["לכשיבואו", "אהרן", "ובניו", "ומשה", "עמהם"]) ∧
    (dresser «aaron» = some «moses» ∧ dresser «moses» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MosesDressingAaronInTheFuture
