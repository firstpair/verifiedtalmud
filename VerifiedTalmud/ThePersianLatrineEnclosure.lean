import VerifiedTalmud.Catalog
/-! 26a:6. Within the two cases modeled the Persian design counts as sealed, while an open receptacle leaves its contents exposed. The status concerns exposure, independently of whether waste remains inside. -/
namespace Talmud.ThePersianLatrineEnclosure
open Catalog

def words : List String := ["אמר", "רבא", "הני", "בתי", "כסאי", "דפרסאי", "אע\"ג", "דאית", "בהו", "צואה", "כסתומין", "דמו:"]

abbrev exposed186 (persian present : Bool) := present && !persian

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["אמר", "רבא", "הני", "בתי", "כסאי", "דפרסאי"]) ∧
    (exposed186 p true = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["אע\"ג", "דאית", "בהו", "צואה", "כסתומין", "דמו:"]) ∧
    (exposed186 true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ThePersianLatrineEnclosure
