import VerifiedTalmud.Catalog
/-! 21b:4–5. Two readings are given: the daughters of Israel tell their husbands of their state, or they bind themselves to their husbands. The first flag marks decrees beyond God’s own, the second that all were kept. Israel took on more decrees than God imposed and kept them. -/
namespace Talmud.DoorsThatTellAndOldDecrees
open Catalog

def paragraph4 : List String := ["ועל", "פתחינו", "כל", "מגדים", "אלו", "בנות", "ישראל", "שמגידות", "פתחיהן", "לבעליהן", "ל\"א", "שאוגדות", "פתחיהן", "לבעליהן"]
def paragraph5 : List String := ["חדשים", "גם", "ישנים", "דודי", "צפנתי", "לך", "אמרה", "כנסת", "ישראל", "לפני", "הקב\"ה", "רבונו", "של", "עולם", "הרבה", "גזירות", "גזרתי", "על", "עצמי", "יותר", "ממה", "שגזרת", "עלי", "וקיימתים"]

def words : List String := paragraph4 ++ paragraph5
abbrev readings (tells binds : Bool) : Nat := (if tells then 1 else 0) + (if binds then 1 else 0)
abbrev keptMore (ownDecreesMore keptAll : Bool) : Bool := ownDecreesMore && keptAll

theorem textualCase  :
    ((words.drop 4).take 6 = ["אלו", "בנות", "ישראל", "שמגידות", "פתחיהן", "לבעליהן"]) ∧
    (readings true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 10 = ["הרבה", "גזירות", "גזרתי", "על", "עצמי", "יותר", "ממה", "שגזרת", "עלי", "וקיימתים"]) ∧
    (keptMore true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoorsThatTellAndOldDecrees
