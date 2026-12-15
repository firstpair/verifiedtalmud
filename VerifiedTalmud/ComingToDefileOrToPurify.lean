import VerifiedTalmud.Catalog
/-! 104a:8. Reish Lakish, on “if it concerns scorners he scorns them”: the door is opened for him, but no more. The flags mark coming to purify and coming to defile. He is helped. -/
namespace Talmud.ComingToDefileOrToPurify
open Catalog

def words : List String := ["וליעול", "בהך", "מסייע", "ליה", "לריש", "לקיש)", "דאמר", "ר\"ל", "מ\"ד", "(משלי", "ג,", "לד)", "אם", "ללצים", "הוא", "יליץ", "ולענוים", "יתן", "חן", "בא", "ליטמא", "פותחין", "לו", "בא", "ליטהר", "מסייעים", "אותו"]

abbrev heavenResponse (toPurify toDefile : Bool) : String := if toPurify then "helped" else if toDefile then "door opened" else "none"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 19).take 4 = ["בא", "ליטמא", "פותחין", "לו"]) ∧
    (heavenResponse false true = "door opened" ∧ heavenResponse false false = "none" ∧ heavenResponse p false = (if p then "helped" else "none")) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 23).take 4 = ["בא", "ליטהר", "מסייעים", "אותו"]) ∧
    (heavenResponse true false = "helped") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ComingToDefileOrToPurify
