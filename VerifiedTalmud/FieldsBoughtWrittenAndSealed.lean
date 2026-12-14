import VerifiedTalmud.Catalog
/-! 160b:8. It is good advice: the flags mark payment and a written deed. To liken three to two, in the dispute of Rabbi Akiva and the Rabbis; a set of two or more is a valid testimony. -/
namespace Talmud.FieldsBoughtWrittenAndSealed
open Catalog

def words : List String := ["והני", "להכי", "הוא", "דאתו", "כל", "חד", "וחד", "למילתיה", "הוא", "דאתא", "לכדתניא", "(ירמיהו", "לב,", "מד)", "שדות", "בכסף", "יקנו", "וכתוב", "בספר", "וחתום", "עצה", "טובה", "קא", "משמע", "לן", "ואקח", "את", "ספר", "המקנה", "הכי", "הוה", "מעשה", "על", "פי", "שנים", "עדים", "או", "על", "פי", "שלשה", "עדים", "להקיש", "שלשה", "לשנים", "בפלוגתא", "דרבי", "עקיבא", "ורבנן"]

abbrev validWitnesses (n : Nat) : Bool := decide (n ≥ 2)
abbrev bestPractice (paid written : Bool) : Bool := paid && written

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 45).take 2 = ["דרבי", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 20).take 5 = ["עצה", "טובה", "קא", "משמע", "לן"]) ∧
    (bestPractice true true = true ∧ bestPractice true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 32).take 9 = ["על", "פי", "שנים", "עדים", "או", "על", "פי", "שלשה", "עדים"]) ∧
    (validWitnesses 2 = true ∧ validWitnesses 3 = true ∧ validWitnesses 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FieldsBoughtWrittenAndSealed
