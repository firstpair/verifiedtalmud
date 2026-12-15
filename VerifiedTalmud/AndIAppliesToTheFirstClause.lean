import VerifiedTalmud.Catalog
/-! 11b:7–9. If they are clever, each pays for the other’s shaving and no other nazirites are needed; otherwise they pay for two other nazirites. Since he added “and it is incumbent upon me”, “and I” refers to the first clause alone. -/
namespace Talmud.AndIAppliesToTheFirstClause
open Catalog

def paragraph7 : List String := ["מתני׳", "הריני", "נזיר", "ועלי", "לגלח", "נזיר", "ושמע", "חבירו", "ואמר", "ואני", "ועלי", "לגלח", "נזיר", "אם", "היו", "פקחים", "מגלחין", "זה", "את", "זה", "ואם", "לאו", "מגלחין", "נזירים", "אחרים:"]
def paragraph8 : List String := ["גמ׳", "איבעיא", "להו", "שמע", "חבירו", "ואמר", "ואני", "מהו", "ואני", "אכוליה", "דיבורא", "משמע", "או", "דלמא", "אפלגיה", "דדיבורא", "משמע", "את\"ל", "אפלגיה", "דדיבורא", "משמע", "ארישא", "או", "אסיפא"]
def paragraph9 : List String := ["תא", "שמע", "ואני", "ועלי", "לגלח", "נזיר", "אם", "היו", "פקחים", "מגלחין", "זה", "את", "זה", "מדקאמר", "ואני", "ועלי", "ש\"מ", "ואני", "אפלגיה", "דדיבורא", "אמרי", "אין", "אפלגיה", "דדיבורא", "משמע", "מיהו", "ארישא", "או", "אסיפא", "מינה", "מדקאמר", "ועלי", "לגלח", "ש\"מ", "ואני", "על", "תחילת", "דיבורא", "משמע"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev othersNeeded (clever : Bool) : Nat := if clever then 0 else 2
abbrev andIApplies (firstPart secondPart : Bool) : Bool := firstPart && !secondPart

theorem textualCase  :
    ((words.drop 13).take 7 = ["אם", "היו", "פקחים", "מגלחין", "זה", "את", "זה"]) ∧
    (othersNeeded true = 0 ∧ othersNeeded false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 83).take 5 = ["ואני", "על", "תחילת", "דיבורא", "משמע"]) ∧
    (andIApplies true false = true ∧ andIApplies true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AndIAppliesToTheFirstClause
