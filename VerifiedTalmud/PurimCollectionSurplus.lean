import VerifiedTalmud.Catalog
/-! 78b:4–5. The first flag records a deviation, the second that the dyer acquired the wool by changing it. That acquisition explains the ruling without any general principle. With c collected and s spent on the meal, the charity fund receives the rest, so the whole sum is accounted for. -/
namespace Talmud.PurimCollectionSurplus
open Catalog

def paragraph4 : List String := ["ממאי", "דלמא", "שאני", "התם", "דקניא", "בשינוי", "מעשה"]
def paragraph5 : List String := ["אלא", "הא", "רבי", "מאיר", "דמגבת", "פורים", "דתניא", "מגבת", "פורים", "לפורים", "מגבת", "העיר", "לאותה", "העיר", "ואין", "מדקדקין", "בדבר", "אבל", "לוקחין", "את", "העגלים", "ושוחטין", "ואוכלים", "אותן", "והמותר", "יפול", "לכיס", "של", "צדקה"]

def words : List String := paragraph4 ++ paragraph5
abbrev proves (deviated acquiredByChange : Bool) := deviated && !acquiredByChange
abbrev toCharity (collected spent : Nat) := collected - spent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 8).take 4 = ["הא", "רבי", "מאיר", "דמגבת"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 3 = ["דקניא", "בשינוי", "מעשה"]) ∧
    (proves true a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c s : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 31).take 5 = ["והמותר", "יפול", "לכיס", "של", "צדקה"]) ∧
    (s ≤ c → toCharity c s + s = c) := by
  refine ⟨by decide, ?_⟩
  unfold toCharity
  omega

end Talmud.PurimCollectionSurplus
