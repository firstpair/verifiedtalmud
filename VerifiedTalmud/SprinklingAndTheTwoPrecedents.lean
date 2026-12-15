import VerifiedTalmud.Catalog
/-! 4a:2. Model Rabbi Yohanan’s objection by taking sprinkling as present at the inauguration and absent at Sinai. Leave the response open. Both proposed derivations address seclusion. Test whether a precedent must additionally explain sprinkling. -/
namespace Talmud.SprinklingAndTheTwoPrecedents
open Catalog

def words : List String := ["אמר", "ליה", "ר'", "יוחנן", "לריש", "לקיש", "בשלמא", "לדידי", "דילפינא", "ממלואים", "היינו", "דתניא", "זה", "וזה", "מזין", "עליו", "כל", "שבעה", "מכל", "חטאות", "שהיו", "שם", "דהואי", "נמי", "הזאה", "במלואים", "אלא", "לדידך", "דילפת", "מסיני", "הזאה", "בסיני", "מי", "הואי"]

inductive Precedent where | inauguration | sinai deriving DecidableEq
abbrev parallels (p : Precedent) (requireSprinkling : Bool) := !requireSprinkling || p == .inauguration

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 2 = ["לריש", "לקיש"]) else
  false

theorem textualCase (p : Precedent) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 2 = ["דילפינא", "ממלואים"] ∧
     (words.drop 12).take 6 = ["זה", "וזה", "מזין", "עליו", "כל", "שבעה"] ∧
     (words.drop 22).take 4 = ["דהואי", "נמי", "הזאה", "במלואים"]) ∧
    (parallels p true = true ↔ p = .inauguration) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 26).take 8 = ["אלא", "לדידך", "דילפת", "מסיני", "הזאה", "בסיני", "מי", "הואי"]) ∧
    (parallels .sinai r ≠ parallels .inauguration r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SprinklingAndTheTwoPrecedents
