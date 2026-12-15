import VerifiedTalmud.Catalog
/-! 66b:11. Record the movement of the group as they leave Jerusalem. Compare only the students and the young woman at their described moments. -/
namespace Talmud.TheEncounterLeavingJerusalem
open Catalog

def words : List String := ["ת\"ר", "מעשה", "ברבן", "יוחנן", "בן", "זכאי", "שהיה", "רוכב", "על", "החמור", "והיה", "יוצא", "מירושלים", "והיו", "תלמידיו", "מהלכין", "אחריו", "ראה", "ריבה", "אחת", "שהיתה", "מלקטת", "שעורים", "מבין", "גללי", "בהמתן", "של", "ערביים", "כיון", "שראתה", "אותו", "נתעטפה", "בשערה", "ועמדה", "לפניו"]

inductive Place where | behind | before deriving DecidableEq
abbrev position (student : Bool) := if student then Place.behind else Place.before

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 2).take 4 = ["ברבן", "יוחנן", "בן", "זכאי"]) else
  false

theorem textualCase  :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 13).take 4 = ["והיו", "תלמידיו", "מהלכין", "אחריו"]) ∧
    (position true = .behind) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 33).take 2 = ["ועמדה", "לפניו"]) ∧
    (position s = .before ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheEncounterLeavingJerusalem
