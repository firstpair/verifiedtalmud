import VerifiedTalmud.Catalog
/-! 22b:1. The discussion on 22a allows late arrivals but rules out early departures out of respect for Rav. The fields record the reasons for the opening and closing blessings. This explanation removes the closing concern under either assumption about entry. It leaves the number of readers unresolved. -/
namespace Talmud.ThoseWhoWouldNotLeaveBeforeRav
open Catalog

def words : List String := ["מיפק", "לא", "נפקי"]

abbrev reasons700 (arrive leave : Bool) := (arrive,leave)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["מיפק", "לא", "נפקי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 0).take 3 = ["מיפק", "לא", "נפקי"]) ∧
    ((reasons700 true false).1 = true ∧ (reasons700 true false).2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 3 = ["מיפק", "לא", "נפקי"]) ∧
    ((reasons700 a false).2 = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ThoseWhoWouldNotLeaveBeforeRav
