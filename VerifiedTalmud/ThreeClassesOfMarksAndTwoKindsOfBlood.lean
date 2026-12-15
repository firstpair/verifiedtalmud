import VerifiedTalmud.Catalog
/-! 19a:8–10. Use the three classes in the objection, restricting each to the impure cases being compared. Identify the example offered against the analogy to two types of blood without resolving the later discussion. -/
namespace Talmud.ThreeClassesOfMarksAndTwoKindsOfBlood
open Catalog

def paragraph8 : List String := ["אלא", "מעתה", "בין", "נגע", "לנגע", "הכי", "נמי", "בין", "נגע", "טמא", "לנגע", "טהור", "וכי", "תימא", "ה\"נ", "נגע", "טהור", "מי", "איכא", "וכי", "תימא", "(ויקרא", "יג,", "יג)", "כולו", "הפך", "לבן", "טהור", "הוא", "ההוא", "בוהק", "מקרי"]
def paragraph9 : List String := ["אלא", "בין", "נגעי", "אדם", "לנגעי", "בתים", "ולנגעי", "בגדים", "וכולן", "טמאין", "הכא", "נמי", "בין", "דם", "נדה", "לדם", "זיבה", "וכולן", "טמאין"]
def paragraph10 : List String := ["האי", "מאי", "בשלמא", "התם", "איכא", "לאפלוגי", "בנגעי", "אדם", "ובפלוגתא", "דרבי", "יהושע", "ורבנן"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
inductive Mark where | person | house | garment deriving DecidableEq
abbrev classified (m : Mark) := m ∈ [Mark.person,.house,.garment]
abbrev dispute := («rabbi-yehoshua-b-hananyah»,Mark.person)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 60).take 2 = ["דרבי", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 33).take 9 = ["בין", "נגעי", "אדם", "לנגעי", "בתים", "ולנגעי", "בגדים", "וכולן", "טמאין"]) ∧
    (∀ m : Mark, ∃ n : Mark, n ≠ m ∧ classified m ∧ classified n) := by
  refine ⟨by decide, ?_⟩
  intro m; cases m <;> first | exact ⟨.person, by decide⟩ | exact ⟨.house, by decide⟩

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 42).take 9 = ["הכא", "נמי", "בין", "דם", "נדה", "לדם", "זיבה", "וכולן", "טמאין"] ∧
     (words.drop 55).take 8 = ["איכא", "לאפלוגי", "בנגעי", "אדם", "ובפלוגתא", "דרבי", "יהושע", "ורבנן"]) ∧
    (dispute.1 = «rabbi-yehoshua-b-hananyah» ∧ classified dispute.2 ∧ dispute.2 ≠ .garment) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeClassesOfMarksAndTwoKindsOfBlood
