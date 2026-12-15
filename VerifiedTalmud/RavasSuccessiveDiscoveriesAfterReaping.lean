import VerifiedTalmud.Catalog
/-! 70b:5. The conjunction on the second reaping marks repetition. Both episodes include grinding and the same fig measure. Use the continuation on 71a:1. Each flag says the corresponding later labor is covered through the first offering. Count the later labors still uncovered. -/
namespace Talmud.RavasSuccessiveDiscoveriesAfterReaping
open Catalog

def words : List String := ["אמר", "רבא", "קצר", "וטחן", "כגרוגרת", "בשגגת", "שבת", "וזדון", "מלאכות", "וחזר", "וקצר", "וטחן", "כגרוגרת", "בזדון", "שבת", "ושגגת", "מלאכות", "ונודע", "לו", "על", "קצירה", "וטחינה", "של", "שגגת", "שבת", "וזדון", "מלאכות", "וחזר", "ונודע", "לו", "על", "קצירה", "ועל", "טחינה", "של", "זדון", "שבת", "ושגגת", "מלאכות"]

abbrev speaker := «rava»
abbrev firstActs := (words.drop 2).take 3
abbrev secondActs := (words.drop 10).take 3
abbrev uncovered (reaped ground : Bool) : Nat := (if reaped then 0 else 1) + (if ground then 0 else 1)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 2).take 7 = ["קצר", "וטחן", "כגרוגרת", "בשגגת", "שבת", "וזדון", "מלאכות"] ∧
     (words.drop 9).take 8 = ["וחזר", "וקצר", "וטחן", "כגרוגרת", "בזדון", "שבת", "ושגגת", "מלאכות"]) ∧
    (speaker = «rava» ∧ firstActs.head? = some "קצר" ∧ secondActs.head? = some "וקצר" ∧ firstActs.tail = secondActs.tail) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 17).take 5 = ["ונודע", "לו", "על", "קצירה", "וטחינה"] ∧
     (words.drop 27).take 7 = ["וחזר", "ונודע", "לו", "על", "קצירה", "ועל", "טחינה"]) ∧
    (uncovered r g = 0 ↔ r = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases g <;> decide

end Talmud.RavasSuccessiveDiscoveriesAfterReaping
