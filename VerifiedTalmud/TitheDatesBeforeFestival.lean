import VerifiedTalmud.Catalog
/-! 57b:7. Assume a month of twenty-nine days, so that the next day is the first of the following month. Record the day numbers of his three dates in order. -/
namespace Talmud.TitheDatesBeforeFestival
open Catalog

def words : List String := ["בן", "עזאי", "אומר", "בעשרים", "ותשעה", "באדר", "באחד", "בסיון", "בעשרים", "ותשעה", "באב", "ר'", "אלעזר", "ורבי", "שמעון", "אומרים", "באחד", "בניסן", "באחד", "בסיון", "בכ\"ט", "באלול", "ולמה", "אמרו", "בעשרים", "ותשעה", "באלול", "ולא", "אמרו", "באחד", "בתשרי", "מפני", "שהוא", "יום", "טוב", "ואי", "אפשר", "לעשר", "ביום", "טוב", "לפיכך", "הקדימוהו", "בעשרים", "ותשעה", "באלול"]

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 1).take 1 = ["עזאי"]) else
  false

theorem textualCase (len day : Nat) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 24).take 7 = ["בעשרים", "ותשעה", "באלול", "ולא", "אמרו", "באחד", "בתשרי"]) ∧
    (len = 29 → day = 29 → day + 1 - len = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a s b : Nat) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 0).take 11 = ["בן", "עזאי", "אומר", "בעשרים", "ותשעה", "באדר", "באחד", "בסיון", "בעשרים", "ותשעה", "באב"]) ∧
    (a = 29 → s = 1 → b = 29 → a = b ∧ s < a) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TitheDatesBeforeFestival
