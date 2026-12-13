import VerifiedTalmud.Catalog
/-! 86b:35. For more than one couple, the number of date entries separates Rabbi Yoḥanan’s common heading from the separate formulas. A single couple is exactly the case in which both patterns predict the same number of date entries. -/
namespace Talmud.OneDateOrSeveral
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן", "זמן", "אחד", "לכולן", "זהו", "כלל", "זמן", "לכל", "אחד", "ואחד", "זהו", "טופס"]

def occurrences (shared : Bool) (couples : Nat) := if shared then 1 else couples

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 5 = ["זמן", "אחד", "לכולן", "זהו", "כלל"] ∧
     (words.drop 8).take 6 = ["זמן", "לכל", "אחד", "ואחד", "זהו", "טופס"]) ∧
    (1 < n → occurrences true n < occurrences false n) := by
  refine ⟨by decide, ?_⟩
  simp [occurrences]

theorem consequence (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 14 = ["אמר", "רבי", "יוחנן", "זמן", "אחד", "לכולן", "זהו", "כלל", "זמן", "לכל", "אחד", "ואחד", "זהו", "טופס"]) ∧
    (occurrences true n = occurrences false n ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [occurrences, eq_comm]

end Talmud.OneDateOrSeveral
