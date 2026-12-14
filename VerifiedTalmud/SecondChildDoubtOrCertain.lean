import VerifiedTalmud.Catalog
/-! 37a:10–11. Code fit as zero, doubtful mamzer as one and certain mamzer as two. The first flag marks the first child, the second selects the dissenting view. The second child is a certain mamzer and so may marry a mamzeret. The dissenting tanna has namesakes and is not named in the model. -/
namespace Talmud.SecondChildDoubtOrCertain
open Catalog

def paragraph10 : List String := ["ת\"ר", "ראשון", "ראוי", "להיות", "כהן", "גדול", "ושני", "ממזר", "מספק", "רבי", "אליעזר", "בן", "יעקב", "אומר", "אין", "ממזר", "מספק"]
def paragraph11 : List String := ["מאי", "קאמר", "אמר", "אביי", "הכי", "קאמר", "ראשון", "ראוי", "להיות", "כהן", "גדול", "ושני", "ספק", "ממזר", "ואסור", "בממזרת", "ר'", "אליעזר", "אומר", "אינו", "ספק", "ממזר", "אלא", "ודאי", "ממזר", "ומותר", "בממזרת"]

def words : List String := paragraph10 ++ paragraph11
abbrev status (first secondView : Bool) : Nat := if first then 0 else if secondView then 2 else 1
abbrev mayMarryMamzeret (s : Nat) : Bool := decide (s = 2)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 19).take 4 = ["אמר", "אביי", "הכי", "קאמר"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 8 = ["ראשון", "ראוי", "להיות", "כהן", "גדול", "ושני", "ממזר", "מספק"]) ∧
    (status true v = 0 ∧ status false false = 1) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 36).take 8 = ["אינו", "ספק", "ממזר", "אלא", "ודאי", "ממזר", "ומותר", "בממזרת"]) ∧
    (status false true = 2 ∧ mayMarryMamzeret (status false true) = true ∧ mayMarryMamzeret (status false false) = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondChildDoubtOrCertain
