import VerifiedTalmud.Catalog
/-! 12a:3–5. Both. Inner too. -/
namespace Talmud.AshesNearAltar
open Catalog

def paragraph3 : List String := ["אימא", "אידי", "ואידי", "במזבח", "החיצון", "ולקבוע", "לו", "מקום"]
def paragraph4 : List String := ["א\"כ", "לימא", "קרא", "אצל", "המזבח", "מאי", "(ויקרא", "ו,", "ג)", "הדשן", "דאפילו", "מזבח", "הפנימי"]
def paragraph5 : List String := ["מנורה", "מנלן", "דשן", "הדשן:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev inner5211 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 4 = ["אידי", "ואידי", "במזבח", "החיצון"]) ∧
    (inner5211 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 8 = ["מאי", "(ויקרא", "ו,", "ג)", "הדשן", "דאפילו", "מזבח", "הפנימי"]) ∧
    (inner5211 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshesNearAltar
