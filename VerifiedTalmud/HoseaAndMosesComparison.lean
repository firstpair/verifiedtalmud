import VerifiedTalmud.Catalog
/-! 87b:4. When Moses is proposed as an example to Hosea, two sons and one daughter have been born. The three children are the antecedent of Hosea’s collective reply. If the later plural includes the daughter, the count is one more than if it is restricted to the sons. Both readings preserve the plurality appealed to by Hosea. -/
namespace Talmud.HoseaAndMosesComparison
open Catalog

def words : List String := ["לאחר", "שנולדו", "[לו]", "שני", "בנים", "ובת", "אחת", "אמר", "לו", "הקב\"ה", "להושע", "לא", "היה", "לך", "ללמוד", "ממשה", "רבך", "שכיון", "שדברתי", "עמו", "פירש", "מן", "האשה", "אף", "אתה", "בדול", "עצמך", "ממנה", "אמר", "לו", "רבש\"ע", "יש", "לי", "בנים", "ממנה", "ואין", "אני", "יכול", "להוציאה", "ולא", "לגרשה"]

def children (sons daughters : Nat) := sons = 2 ∧ daughters = 1

def inPassage (p : Person) : Bool :=
  if p = «hoshea-(the-prophet)» then decide ((words.drop 10).take 1 = ["להושע"]) else
  if p = «moses» then decide ((words.drop 15).take 1 = ["ממשה"]) else
  false

theorem textualCase (s d : Nat) :
    (inPassage «hoshea-(the-prophet)» = true ∧
     inPassage «moses» = true ∧
     (words.drop 0).take 7 = ["לאחר", "שנולדו", "[לו]", "שני", "בנים", "ובת", "אחת"] ∧
     (words.drop 10).take 7 = ["להושע", "לא", "היה", "לך", "ללמוד", "ממשה", "רבך"]) ∧
    (children s d → s+d = 3 ∧ s=d+1) := by
  refine ⟨by decide, ?_⟩
  unfold children
  omega

theorem consequence (s d : Nat) :
    (inPassage «hoshea-(the-prophet)» = true ∧
     inPassage «moses» = true ∧
     (words.drop 3).take 4 = ["שני", "בנים", "ובת", "אחת"] ∧
     (words.drop 31).take 4 = ["יש", "לי", "בנים", "ממנה"]) ∧
    (children s d → 2 ≤ s ∧ 2 ≤ s+d ∧ (s+d)-s = 1) := by
  refine ⟨by decide, ?_⟩
  unfold children
  omega

end Talmud.HoseaAndMosesComparison
