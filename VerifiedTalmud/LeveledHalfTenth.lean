import VerifiedTalmud.Catalog
/-! 87b:13. Assume vessels for the same griddle offering follow the same leveling practice. Rabbi Meir’s leveled tenth then yields a leveled half. For this argument to establish the conclusion, both the common use of the vessels and the shared premise across views are needed. -/
namespace Talmud.LeveledHalfTenth
open Catalog

def words : List String := ["מדאמר", "ר'", "מאיר", "עשרון", "מחוק", "חצי", "עשרון", "נמי", "מחוק", "מדר'", "מאיר", "מחוק", "לרבנן", "נמי", "מחוק"]

def halfLeveled (tenthLeveled sameOffering : Bool) := tenthLeveled && sameOffering
def sagesHalf (tenthLeveled sameOffering sharedUse : Bool) :=
  halfLeveled tenthLeveled sameOffering && sharedUse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 9 = ["מדאמר", "ר'", "מאיר", "עשרון", "מחוק", "חצי", "עשרון", "נמי", "מחוק"]) ∧
    (halfLeveled true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (same shared : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 6 = ["מדר'", "מאיר", "מחוק", "לרבנן", "נמי", "מחוק"]) ∧
    (sagesHalf true same shared = true ↔ same = true ∧ shared = true) := by
  refine ⟨by decide, ?_⟩
  cases same <;> cases shared <;> decide

end Talmud.LeveledHalfTenth
