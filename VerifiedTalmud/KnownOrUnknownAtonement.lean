import VerifiedTalmud.Catalog
/-! 18b:9. A true flag means the doubt became known to the person. Abaye offers this as a possibility, not a ruling. Rava cites the Mishnah as covering both a known and an unknown doubt. -/
namespace Talmud.KnownOrUnknownAtonement
open Catalog

def words : List String := ["הא", "בהעלם", "אחת", "אכלינון", "א\"ל", "אביי", "ומאן", "לימא", "לן", "דיום", "הכיפורים", "מכפר", "על", "דלא", "מתידע", "ליה", "דילמא", "והוא", "דמתידע", "ליה", "א\"ל", "רבא", "הודע", "ולא", "הודע", "תנן"]

abbrev abayeSuggestion (known : Bool) := known
abbrev ravaReading (_known : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 21).take 1 = ["רבא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 7 = ["דיום", "הכיפורים", "מכפר", "על", "דלא", "מתידע", "ליה"] ∧
     (words.drop 16).take 4 = ["דילמא", "והוא", "דמתידע", "ליה"]) ∧
    (abayeSuggestion k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 4 = ["הודע", "ולא", "הודע", "תנן"]) ∧
    (abayeSuggestion k ≠ ravaReading k ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.KnownOrUnknownAtonement
