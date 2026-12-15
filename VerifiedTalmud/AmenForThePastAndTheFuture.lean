import VerifiedTalmud.Catalog
/-! 18b:1–2. The first flag marks defilement in the future, the second Rabbi Meir’s view. On the anonymous view the oath covers only the past. ר"מ is Rabbi Meir: the second “amen” also covers the future. -/
namespace Talmud.AmenForThePastAndTheFuture
open Catalog

def paragraph1 : List String := ["ושומרת", "יבם", "וכנוסה", "אמן", "שלא", "נטמאתי", "ואם", "נטמאתי", "יבואו", "בי"]
def paragraph2 : List String := ["ר\"מ", "אומר", "אמן", "שלא", "נטמאתי", "אמן", "שלא", "אטמא"]

def words : List String := paragraph1 ++ paragraph2
abbrev covers (future meirView : Bool) : Bool := !future || meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 10).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 7 = ["אמן", "שלא", "נטמאתי", "ואם", "נטמאתי", "יבואו", "בי"]) ∧
    (covers false m = true ∧ covers true false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 8 = ["ר\"מ", "אומר", "אמן", "שלא", "נטמאתי", "אמן", "שלא", "אטמא"]) ∧
    (covers true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.AmenForThePastAndTheFuture
