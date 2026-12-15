import VerifiedTalmud.Catalog
/-! 7a:14. Hold inadvertent death fixed and classify the direction of the actor’s activity in the list. Compare only the two implements repeated in the contrasting clause. -/
namespace Talmud.DescentInTheExamplesOfInadvertentDeath
open Catalog

def words : List String := ["מתני׳", "אלו", "הן", "הגולין", "ההורג", "נפש", "בשגגה", "היה", "מעגל", "במעגילה", "ונפלה", "עליו", "והרגתו", "היה", "משלשל", "בחבית", "ונפלה", "עליו", "והרגתו", "היה", "יורד", "בסולם", "ונפל", "עליו", "והרגתו", "הרי", "זה", "גולה", "אבל", "אם", "היה", "מושך", "במעגילה", "ונפלה", "עליו", "והרגתו", "היה", "דולה", "בחבית", "ונפסק", "החבל", "ונפלה", "עליו", "והרגתו"]

inductive Activity60 where | roller | barrel | ladder deriving DecidableEq
open Activity60
abbrev inList60 (a : Activity60) (down : Bool) := down && decide (a ∈ [roller,barrel,ladder])

theorem textualCase (a : Activity60) :
    ((words.drop 4).take 3 = ["ההורג", "נפש", "בשגגה"] ∧
     (words.drop 19).take 9 = ["היה", "יורד", "בסולם", "ונפל", "עליו", "והרגתו", "הרי", "זה", "גולה"]) ∧
    (inList60 a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 28).take 5 = ["אבל", "אם", "היה", "מושך", "במעגילה"] ∧
     (words.drop 36).take 3 = ["היה", "דולה", "בחבית"]) ∧
    (inList60 roller false ≠ inList60 roller true ∧ inList60 barrel false ≠ inList60 barrel true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DescentInTheExamplesOfInadvertentDeath
