import VerifiedTalmud.Catalog
/-! 83b:6–9. Source 0 is teruma, penalty 1 death at the hand of Heaven; source 1 is notar, penalty 2 karet. Notar shares more features with sacrificial service, including public profanation, which would make the penalty karet. -/
namespace Talmud.ProfanationLearnedFromTeruma
open Catalog

def paragraph6 : List String := ["ויליף", "חילול", "חילול", "מתרומה", "מה", "להלן", "במיתה", "אף", "כאן", "במיתה"]
def paragraph7 : List String := ["ונילף", "חילול", "חילול", "מנותר", "מה", "להלן", "כרת", "אף", "כאן", "כרת"]
def paragraph8 : List String := ["מסתברא", "מתרומה", "הוה", "ליה", "למילף", "שכן", "גוף", "טמא", "מקוה", "ברבים"]
def paragraph9 : List String := ["אדרבה", "מנותר", "ה\"ל", "למילף", "שכן", "קדש", "פנים", "פיגול", "ונותר", "חילול", "דרבים", "מחילול", "דרבים", "עדיף:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev penalty (source : Nat) : Nat := if source == 0 then 1 else 2

theorem textualCase  :
    ((words.drop 4).take 6 = ["מה", "להלן", "במיתה", "אף", "כאן", "במיתה"]) ∧
    (penalty 0 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 4 = ["חילול", "דרבים", "מחילול", "דרבים"]) ∧
    (penalty 1 = 2 ∧ penalty 0 ≠ penalty 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProfanationLearnedFromTeruma
