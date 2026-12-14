import VerifiedTalmud.Catalog
/-! 12b:9–10. The first flag marks Reish Lakish’s view that she goes free at her father’s death, the second that the father died. The first flag marks a stated view, the second that it was refuted; the Gemara recalls that Reish Lakish’s view was refuted. -/
namespace Talmud.BondmaidFreedAtTheFathersDeath
open Catalog

def paragraph9 : List String := ["ואי", "דלא", "אייתי", "שתי", "שערות", "אי", "איתיה", "לאב", "דאבוה", "הויא", "ואי", "דליתיה", "לאב", "תיפוק", "במיתת", "האב"]
def paragraph10 : List String := ["דאמר", "ריש", "לקיש", "אמה", "העבריה", "קנה", "עצמה", "במיתת", "האב", "מרשות", "האדון", "מקל", "וחומר", "ולאו", "איתותב", "ריש", "לקיש"]

def words : List String := paragraph9 ++ paragraph10
abbrev freedAtFathersDeath (lakishView fatherDied : Bool) := lakishView && fatherDied
abbrev stillHeld (stated refuted : Bool) := stated && !refuted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 3 = ["דאמר", "ריש", "לקיש"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 10).take 6 = ["ואי", "דליתיה", "לאב", "תיפוק", "במיתת", "האב"]) ∧
    (freedAtFathersDeath true true = true ∧ freedAtFathersDeath v false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 29).take 4 = ["ולאו", "איתותב", "ריש", "לקיש"]) ∧
    (stillHeld true true = false ∧ stillHeld true false = true ∧ stillHeld false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BondmaidFreedAtTheFathersDeath
