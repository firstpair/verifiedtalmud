import VerifiedTalmud.Catalog
/-! 48a:11–12. The flags mark that the analogy is applied to the whole matter and that there is a verbal analogy. There is no verbal analogy for half a matter, so it holds only for the whole. The flags mark that we follow Rabbi Akiva and that the verse opens with “and if.” For him the letter vav adds to the preceding subject, so the provisional guilt offering is learned from what precedes it. ר"ע is Rabbi Akiva. -/
namespace Talmud.NoVerbalAnalogyForHalf
open Catalog

def paragraph11 : List String := ["ורבנן", "אין", "גזירה", "שוה", "למחצה", "ור\"ע", "נמי", "אין", "גזירה", "שוה", "למחצה"]
def paragraph12 : List String := ["אין", "הכי", "נמי", "והכא", "בהא", "קמיפלגי", "ר\"ע", "סבר", "ואם", "נפש", "כתיב", "וי\"ו", "מוסיף", "על", "ענין", "ראשון"]

def words : List String := paragraph11 ++ paragraph12
abbrev analogyApplies (wholeMatter gezeraShava : Bool) : Bool := gezeraShava && wholeMatter
abbrev learnsFromPrevious (akivaView vavWritten : Bool) : Bool := akivaView && vavWritten

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 17).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (w g : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 5 = ["ורבנן", "אין", "גזירה", "שוה", "למחצה"]) ∧
    (analogyApplies w g = true ↔ w = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases g <;> decide

theorem consequence (a v : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 3 = ["ואם", "נפש", "כתיב"]) ∧
    (learnsFromPrevious a v = true ↔ a = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases v <;> decide

end Talmud.NoVerbalAnalogyForHalf
