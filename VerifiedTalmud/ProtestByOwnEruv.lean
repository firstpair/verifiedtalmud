import VerifiedTalmud.Catalog
/-! 82b:11–12. All go out by the master’s eiruv except the wife; the first flag marks the wife and the second that she made her own eiruv. Having made their own eiruv is the greatest protest; a spoken objection, the second flag, is not needed. -/
namespace Talmud.ProtestByOwnEruv
open Catalog

def paragraph11 : List String := ["הא", "וכולן", "שעירבו", "ועירב", "עליהן", "רבן", "יוצאין", "בשל", "רבן", "וסתמא", "הוא", "וקתני", "חוץ", "מן", "האשה", "דלא", "נפקי"]
def paragraph12 : List String := ["אמר", "רבא", "כיון", "שעירבו", "אין", "לך", "מיחוי", "גדול", "מזה:"]

def words : List String := paragraph11 ++ paragraph12
abbrev goesByMaster (isWife ownEruv : Bool) := !(isWife && ownEruv)
abbrev protested (ownEruv spokenObjection : Bool) := ownEruv || spokenObjection

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 18).take 3 = ["רבא", "כיון", "שעירבו"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 5 = ["חוץ", "מן", "האשה", "דלא", "נפקי"]) ∧
    (goesByMaster w true = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 21).take 4 = ["אין", "לך", "מיחוי", "גדול"]) ∧
    (protested true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ProtestByOwnEruv
