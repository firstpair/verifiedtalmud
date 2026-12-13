import VerifiedTalmud.Catalog
/-! 45a:18. The passage invokes a teaching attributed to Moses and explains Rabbi Akiva’s statement as an exercise. In a model distinguishing an exercise from an asserted ruling, the distinction changes the classification only for an utterance actually made as an exercise. If the same words can be used to challenge students or to issue a ruling, no classifier given only the fact that the words were spoken can always recover that distinction. -/
namespace Talmud.AkivaAndThePurposeOfTheQuestion
open Catalog

def words : List String := ["ראה", "התלמידים", "מסתכלים", "זה", "בזה", "אמר", "להם", "למה", "הדבר", "קשה", "בעיניכם", "[אמרו", "ליה]", "כשם", "שכל", "התורה", "הלכה", "למשה", "מסיני", "כך", "פחותה", "מבת", "שלש", "שנים", "כשרה", "לכהונה", "הלכה", "למשה", "מסיני", "ואף", "רבי", "עקיבא", "לא", "אמרה", "אלא", "לחדד", "בה", "את", "התלמידים"]

def readAsRuling (uttered exercise : Bool) := uttered && !exercise

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 17).take 1 = ["למשה"]) else
  if p = «rabbi-akiva» then decide ((words.drop 30).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (u e : Bool) :
    (inPassage «moses» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 5 = ["ראה", "התלמידים", "מסתכלים", "זה", "בזה"] ∧
     (words.drop 29).take 10 = ["ואף", "רבי", "עקיבא", "לא", "אמרה", "אלא", "לחדד", "בה", "את", "התלמידים"]) ∧
    (readAsRuling u e ≠ u ↔ u = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases e <;> decide

theorem consequence  :
    (inPassage «moses» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 16).take 3 = ["הלכה", "למשה", "מסיני"] ∧
     (words.drop 35).take 4 = ["לחדד", "בה", "את", "התלמידים"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ u e, f u = readAsRuling u e) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have k := (h true false).symm.trans (h true true); contradiction

end Talmud.AkivaAndThePurposeOfTheQuestion
