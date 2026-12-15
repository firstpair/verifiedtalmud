import VerifiedTalmud.Catalog
/-! 82a:7–8. Use the aligned thirty-day term. Test completion after the wait, leaving the retroactive date separate. Model Ulla’s two answers for the brothers’ division alone. -/
namespace Talmud.TwoTimingQuestionsInKetubot
open Catalog

def paragraph7 : List String := ["והא", "כי", "אתא", "רבין", "א\"ר", "יוחנן", "לא", "קני", "לא", "קשיא", "הא", "דא\"ל", "קני", "מעכשיו", "הא", "דלא", "אמר", "ליה", "קני", "מעכשיו"]
def paragraph8 : List String := ["בעו", "מיניה", "מעולא", "יבם", "ואח\"כ", "חילק", "מהו", "לא", "עשה", "ולא", "כלום", "חילק", "ואח\"כ", "יבם", "מהו", "לא", "עשה", "ולא", "כלום"]

def words : List String := paragraph7 ++ paragraph8
abbrev acquired (fromNow : Bool) (days : Nat) := fromNow = true ∧ 30 ≤ days
inductive Order where | marriageFirst | divisionFirst deriving DecidableEq
abbrev effective : Order → Bool | .marriageFirst => false | .divisionFirst => false

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 2).take 2 = ["אתא", "רבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «ulla» then decide ((words.drop 22).take 1 = ["מעולא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 6).take 14 = ["לא", "קני", "לא", "קשיא", "הא", "דא\"ל", "קני", "מעכשיו", "הא", "דלא", "אמר", "ליה", "קני", "מעכשיו"]) ∧
    ((acquired true d ∧ ¬ acquired false d) ↔ 30 ≤ d) := by
  refine ⟨by decide, ?_⟩
  simp [acquired]

theorem consequence (o : Order) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 23).take 8 = ["יבם", "ואח\"כ", "חילק", "מהו", "לא", "עשה", "ולא", "כלום"] ∧
     (words.drop 31).take 8 = ["חילק", "ואח\"כ", "יבם", "מהו", "לא", "עשה", "ולא", "כלום"]) ∧
    (effective o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TwoTimingQuestionsInKetubot
