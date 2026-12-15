import VerifiedTalmud.Catalog
/-! 24b:20–22. The flags mark a prohibition that has a minimum measure and one that applies even below a measure. The tanna lists only prohibitions that take effect at a measure; an oath takes effect even on less, so it is left out. Misuse of consecrated property requires benefit worth a peruta, so it too has a minimum measure and fits the list. -/
namespace Talmud.OathsBelowTheMeasureAreNotListed
open Catalog

def paragraph20 : List String := ["רב", "אשי", "אמר", "כי", "קתני", "מידי", "דחיילא", "כשיעור", "שבועה", "דחיילא", "אפחות", "מכשיעור", "לא", "קתני"]
def paragraph21 : List String := ["הרי", "הקדש"]
def paragraph22 : List String := ["הא", "בעינן", "שוה", "פרוטה"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev listed (hasMinimumMeasure appliesBelowMeasure : Bool) : Bool := hasMinimumMeasure && !appliesBelowMeasure

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 8).take 6 = ["שבועה", "דחיילא", "אפחות", "מכשיעור", "לא", "קתני"]) ∧
    (listed m true = false ∧ listed true false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 16).take 4 = ["הא", "בעינן", "שוה", "פרוטה"]) ∧
    (listed true false = true ∧ listed false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathsBelowTheMeasureAreNotListed
