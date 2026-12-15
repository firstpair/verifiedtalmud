import VerifiedTalmud.Catalog
/-! 122b:7–9. Assume the two detachment times in the objection with no reattachment. Include weekday detachment under the corrected reading. Restrict the rule to doors of the movable utensils in question. -/
namespace Talmud.DoorsDetachedBeforeOrDuringShabbat
open Catalog

def paragraph7 : List String := ["גמ׳", "כל", "הכלים", "ניטלין", "ואע\"פ", "שנתפרקו", "בשבת", "ולא", "מיבעיא", "בחול"]
def paragraph8 : List String := ["אדרבה", "בשבת", "מוכנין", "על", "גבי", "אביהן", "בחול", "אין", "מוכנין", "על", "גבי", "אביהן"]
def paragraph9 : List String := ["אמר", "אביי", "הכי", "קאמר", "כל", "הכלים", "ניטלין", "בשבת", "ודלתותיהן", "עמהן", "אע\"פ", "שנתפרקו", "בחול", "ניטלין", "בשבת"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev preparedThroughVessel (during : Bool) := during
abbrev movable (during : Bool) := preparedThroughVessel during || !during

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 23).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 6 = ["ואע\"פ", "שנתפרקו", "בשבת", "ולא", "מיבעיא", "בחול"] ∧
     (words.drop 11).take 11 = ["בשבת", "מוכנין", "על", "גבי", "אביהן", "בחול", "אין", "מוכנין", "על", "גבי", "אביהן"]) ∧
    (preparedThroughVessel true = true ∧ preparedThroughVessel false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 22).take 4 = ["אמר", "אביי", "הכי", "קאמר"] ∧
     (words.drop 30).take 7 = ["ודלתותיהן", "עמהן", "אע\"פ", "שנתפרקו", "בחול", "ניטלין", "בשבת"]) ∧
    (movable d = true ∧ (movable d ≠ preparedThroughVessel d ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DoorsDetachedBeforeOrDuringShabbat
