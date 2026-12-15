import VerifiedTalmud.Catalog
/-! 16b:2–3. Read the abbreviation as Meir. Count distinct completed factors. The question uses completion as a necessary condition. Completion removes this objection in both cases. Other conditions can still distinguish the outcomes. -/
namespace Talmud.CompletionAsAConditionInMeirsCase
open Catalog

def paragraph2 : List String := ["אמר", "מר", "ר\"מ", "אומר", "פגול", "וחייבין", "עליו", "כרת", "מכדי", "כרת", "לא", "מיחייב", "עד", "שיקרבו", "כל", "המתירין"]
def paragraph3 : List String := ["דאמר", "מר", "ירצה", "כהרצאת", "כשר", "כך", "הרצאת", "פסול", "מה", "הרצאת", "כשר", "עד", "שיקרבו", "כל", "המתירין", "אף", "הרצאת", "פסול", "עד", "שיקרבו", "כל", "המתירין"]

def words : List String := paragraph2 ++ paragraph3
abbrev complete (doneCount required : Nat) := doneCount = required
abbrev compatible (doneCount required : Nat) (liable : Bool) := liable = true → complete doneCount required

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (d n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 7 = ["כרת", "לא", "מיחייב", "עד", "שיקרבו", "כל", "המתירין"]) ∧
    (d < n → ¬ compatible d n true) := by
  refine ⟨by decide, ?_⟩
  simp [compatible, complete] <;> omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 24).take 14 = ["מה", "הרצאת", "כשר", "עד", "שיקרבו", "כל", "המתירין", "אף", "הרצאת", "פסול", "עד", "שיקרבו", "כל", "המתירין"]) ∧
    (compatible n n true ∧ compatible n n false) := by
  refine ⟨by decide, ?_⟩
  simp [compatible, complete]

end Talmud.CompletionAsAConditionInMeirsCase
