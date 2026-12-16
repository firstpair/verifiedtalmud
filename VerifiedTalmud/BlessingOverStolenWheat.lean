import VerifiedTalmud.Catalog
/-! 6b:4. Rabbi Eliezer keeps the origin of the wheat in view through grinding, baking and separating ḥalla. Encode this specific rebuke for blessing over a separated portion of stolen wheat. With both ritual acts fixed, the original theft remains decisive. -/
namespace Talmud.BlessingOverStolenWheat
open Catalog

def words : List String := ["ר'", "אליעזר", "אומר", "הרי", "שגזל", "סאה", "של", "חטים", "וטחנה", "ואפאה", "והפריש", "ממנה", "חלה", "כיצד", "מברך", "אין", "זה", "מברך", "אלא", "מנאץ", "ועל", "זה", "נאמר", "ובוצע", "ברך", "נאץ", "ה'"]

abbrev sequence217 := (words.drop 8).take 5
abbrev reproach217 (theft separated blessing : Bool) := theft && separated && blessing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 5 = ["וטחנה", "ואפאה", "והפריש", "ממנה", "חלה"]) ∧
    (sequence217 = ["וטחנה","ואפאה","והפריש","ממנה","חלה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 15).take 5 = ["אין", "זה", "מברך", "אלא", "מנאץ"]) ∧
    (reproach217 t true true = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BlessingOverStolenWheat
