import VerifiedTalmud.Catalog
import VerifiedTalmud.LaborPainsInTheDaysOfZiva
/-! 36b:21. The question follows the reading by Shmuel’s father at 36b:20. Compare the proposed broad exemption during the days of ziva with the requirement that the bleeding be due to labor. The flags z and n mark the two day categories. Use the previous day-classification test, this time holding the labor condition true. This is a model of the textual argument about ritual status. -/
namespace Talmud.WhyHerBloodStillMatters
open Catalog

def words : List String := ["והשתא", "דכתיב", "וטמאה", "שבועים", "כנדתה", "דמה", "למה", "לי", "אי", "לאו", "דמה", "הוה", "אמינא", "כנדתה", "ולא", "כזיבתה", "ואפילו", "בשופי", "קמ\"ל"]

abbrev broad1694 := Talmud.LaborPainsInTheDaysOfZiva.pureLabor
abbrev narrow1694 (z n labor : Bool) := broad1694 z n && labor
def inPassage (p : Person) : Bool := [«avuha-di-shmuel»].contains p

theorem textualCase (z n l : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 5).take 3 = ["דמה", "למה", "לי"] ∧
     (words.drop 16).take 3 = ["ואפילו", "בשופי", "קמ\"ל"]) ∧
    (broad1694 z n ≠ narrow1694 z n l ↔ z = true ∧ n = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> cases n <;> cases l <;> decide

theorem consequence (z n : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 13).take 3 = ["כנדתה", "ולא", "כזיבתה"]) ∧
    (narrow1694 z n true = broad1694 z n ∧ narrow1694 z true true = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> cases n <;> decide

end Talmud.WhyHerBloodStillMatters
