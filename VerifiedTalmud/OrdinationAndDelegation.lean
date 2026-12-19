import VerifiedTalmud.Catalog
/-! 84b:1–2. Rava’s rule distinguishes the injured person or ox, for either kind of tortfeasor. If the same lack of ordination settled all cases, collection for injury to the ox would be lost. Suppose Babylonian judges act as agents as in admissions and loans. To reproduce the stated outcomes by agency alone it must be available in one class and withheld in the other. The reason for that limit is still open. -/
namespace Talmud.OrdinationAndDelegation
open Catalog

def paragraph1 : List String := ["אלהים", "בעינן", "וליכא"]
def paragraph2 : List String := ["אלא", "מאי", "שנא", "שור", "בשור", "ושור", "באדם", "דשליחותייהו", "קא", "עבדינן", "מידי", "דהוה", "אהודאות", "והלואות", "אדם", "באדם", "ואדם", "בשור", "נמי", "שליחותייהו", "קא", "עבדינן", "מידי", "דהוה", "אהודאות", "והלואות"]

def words : List String := paragraph1 ++ paragraph2
def context84ap24 : List String := ["רבא", "לטעמיה", "דאמר", "רבא", "נזקי", "שור", "בשור", "ונזקי", "שור", "באדם", "גובין", "אותו", "בבבל", "נזקי", "אדם", "באדם", "ונזקי", "אדם", "בשור", "אין", "גובין", "אותו", "בבבל"]
def context84ap25 : List String := ["מ\"ש", "נזקי", "אדם", "באדם", "ונזקי", "אדם", "בשור", "דלא", "אלהים", "בעינן", "וליכא", "נזקי", "שור", "בשור", "ושור", "באדם", "נמי"]
def collected (humanVictim _humanAgent : Bool) := !humanVictim
def authority (ordained delegated : Bool) := ordained || delegated
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context84ap24.drop 2).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (agent : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["אלהים", "בעינן", "וליכא"]) ∧
    (((context84ap25.drop 11).take 6 = ["נזקי", "שור", "בשור", "ושור", "באדם", "נמי"]) ∧ (authority false false ≠ collected false agent ∧ authority false false = collected true agent)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases agent <;> decide

theorem consequence (ox person a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 7 = ["דשליחותייהו", "קא", "עבדינן", "מידי", "דהוה", "אהודאות", "והלואות"] ∧
     (words.drop 17).take 8 = ["אדם", "באדם", "ואדם", "בשור", "נמי", "שליחותייהו", "קא", "עבדינן"]) ∧
    ((authority false ox = collected false a ∧ authority false person = collected true a) ↔ ox = true ∧ person = false) := by
  refine ⟨by decide, ?_⟩
  cases ox <;> cases person <;> cases a <;> decide

end Talmud.OrdinationAndDelegation
