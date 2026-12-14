import VerifiedTalmud.Catalog
/-! 30b:2–3. Both Rav and Ze’iri permit taking the improvement. The first flag is false for it. The second flag marks Rav’s view that the Sages penalised the body on account of its improvement. -/
namespace Talmud.PenaltyOnTheBody
open Catalog

def paragraph2 : List String := ["כל", "הקודם", "בהן", "זכה:", "אמר", "רב", "בין", "בגופן", "בין", "בשבחן", "וזעירי", "אמר", "בשבחן", "אבל", "לא", "בגופן"]
def paragraph3 : List String := ["במאי", "קמיפלגי", "רב", "סבר", "קנסו", "גופן", "משום", "שבחן", "וזעירי", "סבר", "לא", "קנסו", "גופן", "משום", "שבחן"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayTake (body penalizeBody : Bool) := !body || penalizeBody

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 2 = ["אמר", "רב"]) else
  if p = «zeiri» then decide ((words.drop 10).take 2 = ["וזעירי", "אמר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 12).take 4 = ["בשבחן", "אבל", "לא", "בגופן"]) ∧
    (mayTake false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 18).take 6 = ["רב", "סבר", "קנסו", "גופן", "משום", "שבחן"]) ∧
    (mayTake true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PenaltyOnTheBody
