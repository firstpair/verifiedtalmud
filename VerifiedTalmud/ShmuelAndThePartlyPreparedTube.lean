import VerifiedTalmud.Catalog
/-! 146b:4. Read initial cutting as excluded and replacement of a prepared tube as permitted. Varying the precaution changes the answer only for a tube cut in advance but not yet prepared. On the more restrictive rule, completing preparation matters for a previously cut tube. On the other rule that change never affects permission. -/
namespace Talmud.ShmuelAndThePartlyPreparedTube
open Catalog

def words : List String := ["גובתא", "רב", "אסר", "ושמואל", "שרי", "מחתך", "לכתחלה", "דכ\"ע", "לא", "פליגי", "דאסור", "אהדורי", "דכ\"ע", "לא", "פליגי", "דשרי", "כי", "פליגי", "דחתיכה", "ולא", "מתקנא", "מאן", "דאסר", "גזרינן", "דילמא", "אתי", "למיחתך", "לכתחלה", "ומאן", "דשרי", "לא", "גזרינן"]

def permits (lenient cut prepared : Bool) := cut && (prepared || lenient)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["רב", "אסר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["ושמואל"]) else
  false

theorem textualCase (c p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 6 = ["מחתך", "לכתחלה", "דכ\"ע", "לא", "פליגי", "דאסור"] ∧
     (words.drop 11).take 5 = ["אהדורי", "דכ\"ע", "לא", "פליגי", "דשרי"] ∧
     (words.drop 16).take 5 = ["כי", "פליגי", "דחתיכה", "ולא", "מתקנא"]) ∧
    (permits true c p ≠ permits false c p ↔ c = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

theorem consequence (l c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 5 = ["גזרינן", "דילמא", "אתי", "למיחתך", "לכתחלה"] ∧
     (words.drop 28).take 4 = ["ומאן", "דשרי", "לא", "גזרינן"]) ∧
    (permits l c false ≠ permits l c true ↔ l = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases c <;> decide

end Talmud.ShmuelAndThePartlyPreparedTube
