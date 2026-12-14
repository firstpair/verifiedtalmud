import VerifiedTalmud.Catalog
/-! 17b:5. A true flag denotes washing before the meal and a false flag washing after it. The model distinguishes only the two washings Abaye names. -/
namespace Talmud.CampFinalWaters
open Catalog

def words : List String := ["ופטורין", "מרחיצת", "ידים:", "אמר", "אביי", "לא", "שנו", "אלא", "מים", "ראשונים", "אבל", "מים", "אחרונים", "חובה"]

abbrev obligatory (first : Bool) := !first

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 4).take 1 = ["אביי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 5).take 9 = ["לא", "שנו", "אלא", "מים", "ראשונים", "אבל", "מים", "אחרונים", "חובה"]) ∧
    (obligatory f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["ופטורין", "מרחיצת", "ידים:"]) ∧
    (obligatory a = obligatory b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CampFinalWaters
