import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 31b:4. Use none for an unresolved case. The gaps between columns and between lines are separate questions. Test all pairs of possible answers for compatibility with the two unanswered questions. The fragment imposes no equality constraint. -/
namespace Talmud.TwoTearsBetweenWrittenAreas
open Catalog

def words : List String := ["בעי", "רב", "יהודה", "בר", "אבא", "בין", "דף", "לדף", "בין", "שיטה", "לשיטה", "מאי", "תיקו"]

inductive Gap where | columns | lines deriving DecidableEq
abbrev verdict (g : Gap) : Option Bool := match g with | .columns => none | .lines => none

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-bar-abba» then decide ((words.drop 1).take 4 = ["רב", "יהודה", "בר", "אבא"]) else
  false

theorem textualCase (g : Gap) :
    (inPassage «rav-yehudah-bar-abba» = true ∧
     (words.drop 5).take 8 = ["בין", "דף", "לדף", "בין", "שיטה", "לשיטה", "מאי", "תיקו"]) ∧
    (verdict g = none) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (x y : Bool) :
    (inPassage «rav-yehudah-bar-abba» = true ∧
     (words.drop 11).take 2 = ["מאי", "תיקו"]) ∧
    ((verdict .columns = none ∨ verdict .columns = some x) ∧ (verdict .lines = none ∨ verdict .lines = some y)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.TwoTearsBetweenWrittenAreas
