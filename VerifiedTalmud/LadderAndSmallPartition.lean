import VerifiedTalmud.Catalog
/-! 89b:11–12. First flag: he made a fixed access to his roof; second: the other roof owners did likewise. Since they did not, they removed themselves and he may carry on all the roofs. A dakka of four handbreadths before the upper story permits him to carry on all the roofs; a lower one does not count. -/
namespace Talmud.LadderAndSmallPartition
open Catalog

def paragraph11 : List String := ["כהא", "דאמר", "רב", "נחמן", "עשה", "סולם", "קבוע", "לגגו", "הותר", "בכל", "הגגין", "כולן"]
def paragraph12 : List String := ["אמר", "אביי", "בנה", "עלייה", "על", "גבי", "ביתו", "ועשה", "לפניה", "דקה", "ארבע", "הותר", "בכל", "הגגין", "כולן"]

def words : List String := paragraph11 ++ paragraph12
abbrev permittedAll (fixedAccess othersAccess : Bool) : Bool := fixedAccess && !othersAccess
abbrev dakkaCounts (height : Nat) : Bool := decide (height ≥ 4)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 1 = ["נחמן"]) else
  if p = «abaye» then decide ((words.drop 13).take 1 = ["אביי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 8 = ["עשה", "סולם", "קבוע", "לגגו", "הותר", "בכל", "הגגין", "כולן"]) ∧
    (permittedAll true false = true ∧ permittedAll false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 19).take 4 = ["ועשה", "לפניה", "דקה", "ארבע"]) ∧
    (dakkaCounts 4 = true ∧ dakkaCounts 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LadderAndSmallPartition
