import VerifiedTalmud.Catalog
/-! 57a:1–2. The names are read as omens: Huna, with one nun, promises a miracle (נס); Hanina, Hananya and Yohanan, with two, promise miracles upon miracles, modeled as two. These are names seen in a dream, not the Sages themselves, so no person is named. The first flag marks that the dreamer is worthy, the second that his generation is worthy. Reciting Shema in a dream shows him worthy, but his generation is not, so the Presence does not actually rest on him. -/
namespace Talmud.NamesOfMiraclesInDreams
open Catalog

def paragraph1 : List String := ["הא", "דמסרג", "הא", "דלא", "מסרג", "הרואה", "הונא", "בחלום", "נס", "נעשה", "לו", "חנינא", "חנניא", "יוחנן", "נסי", "נסים", "נעשו", "לו", "הרואה", "הספד", "בחלום", "מן", "השמים", "חסו", "עליו", "ופדאוהו", "והני", "מילי", "בכתבא"]
def paragraph2 : List String := ["העונה", "יהא", "שמיה", "רבא", "מברך", "מובטח", "לו", "שהוא", "בן", "העולם", "הבא", "הקורא", "ק\"ש", "ראוי", "שתשרה", "עליו", "שכינה", "אלא", "שאין", "דורו", "זכאי", "לכך"]

def words : List String := paragraph1 ++ paragraph2
abbrev miracles (n : String) : Nat := if n = "הונא" then 1 else if n = "חנינא" ∨ n = "חנניא" ∨ n = "יוחנן" then 2 else 0
abbrev presenceRests (worthy generationWorthy : Bool) := worthy && generationWorthy

theorem textualCase  :
    ((words.drop 11).take 7 = ["חנינא", "חנניא", "יוחנן", "נסי", "נסים", "נעשו", "לו"]) ∧
    (miracles "הונא" = 1 ∧ miracles "חנינא" = 2 ∧ miracles "יוחנן" = 2 * miracles "הונא") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    ((words.drop 42).take 9 = ["ראוי", "שתשרה", "עליו", "שכינה", "אלא", "שאין", "דורו", "זכאי", "לכך"]) ∧
    (presenceRests true false = false ∧ presenceRests true true = true ∧ presenceRests false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.NamesOfMiraclesInDreams
