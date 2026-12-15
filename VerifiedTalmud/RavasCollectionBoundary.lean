import VerifiedTalmud.Catalog
/-! 26b:9–11. For the otherwise unfit participant, isolate the effect of improper intent from the validity of any other part of the service. Apply the distinction attributed to Rava to the three later rites in the model. -/
namespace Talmud.RavasCollectionBoundary
open Catalog

def paragraph9 : List String := ["לא", "תימא", "זרקו", "לא", "אלא", "אימא", "שחטו", "לא"]
def paragraph10 : List String := ["מאי", "קמ\"ל", "דפסלה", "מחשבה", "תנינא", "לפיכך", "הן", "פוסלין", "במחשבה"]
def paragraph11 : List String := ["הא", "קמ\"ל", "דמקבלה", "ואילך", "לא", "פסלה", "מחשבה", "מ\"ט", "כדרבא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
inductive Rite where | slaughter | collection | conveyance | sprinkling deriving DecidableEq
open Rite
abbrev disqualifies (rite : Rite) (improper : Bool) := rite = slaughter ∧ improper = true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 25).take 1 = ["כדרבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["לא", "תימא", "זרקו", "לא", "אלא", "אימא", "שחטו", "לא"]) ∧
    (disqualifies slaughter true ∧ ¬ disqualifies sprinkling true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Rite) :
    (inPassage «rava» = true ∧
     (words.drop 19).take 7 = ["דמקבלה", "ואילך", "לא", "פסלה", "מחשבה", "מ\"ט", "כדרבא"]) ∧
    (¬ disqualifies r true ↔ r ∈ [collection,conveyance,sprinkling]) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RavasCollectionBoundary
