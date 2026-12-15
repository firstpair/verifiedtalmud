import VerifiedTalmud.Catalog
/-! 15a:1–4. Measure each position by its distance from the altar. Test the first handoff alone. Assume return to the same qualified priest and fixed distinct positions. The broader repair question remains open. -/
namespace Talmud.TheOutwardHandoffAndRepair
open Catalog

def paragraph1 : List String := ["אפשר", "לתקונה", "או", "לא", "אפשר", "לתקונה"]
def paragraph2 : List String := ["ת\"ש", "קבל", "הכשר", "ונתן", "לפסול", "יחזיר", "לכשר"]
def paragraph3 : List String := ["ונהי", "נמי", "דיחזור", "הכשר", "ויקבלנו", "אי", "סלקא", "דעתך", "לא", "אפשר", "לתקונה", "איפסלא", "לה"]
def paragraph4 : List String := ["מי", "סברת", "דקאי", "זר", "גואי", "לא", "דקאי", "זר", "בראי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev toward (sender receiver : Nat) : Prop := receiver < sender
abbrev testsRepair (sender receiver : Nat) : Prop := toward sender receiver

theorem textualCase (p outsider : Nat) :
    ((words.drop 7).take 6 = ["קבל", "הכשר", "ונתן", "לפסול", "יחזיר", "לכשר"] ∧
     (words.drop 31).take 4 = ["לא", "דקאי", "זר", "בראי"]) ∧
    (p < outsider → ¬ testsRepair p outsider) := by
  refine ⟨by decide, ?_⟩
  unfold testsRepair toward
  omega

theorem consequence (p q : Nat) :
    ((words.drop 26).take 9 = ["מי", "סברת", "דקאי", "זר", "גואי", "לא", "דקאי", "זר", "בראי"]) ∧
    (p ≠ q → (toward q p ↔ ¬ toward p q)) := by
  refine ⟨by decide, ?_⟩
  unfold toward
  omega

end Talmud.TheOutwardHandoffAndRepair
