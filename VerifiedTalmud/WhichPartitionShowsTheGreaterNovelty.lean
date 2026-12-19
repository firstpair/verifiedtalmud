import VerifiedTalmud.Catalog
/-! 72b:5. On Rav Naḥman’s reading the schools disagree at both divider strengths. Requiring separate contributions is more striking at the weaker divider of pegs. A stronger divider here is still short of the ceiling. If priority is given to showing the reach of permission, the stronger partition is the informative case for a single contribution. The weaker one instead highlights stringency. -/
namespace Talmud.WhichPartitionShowsTheGreaterNovelty
open Catalog

def words : List String := ["וליפלגי", "במסיפס", "להודיעך", "כחן", "דב\"ש", "כח", "דהיתרא", "עדיף"]

def context72bp4 : List String := ["אמר", "לך", "רב", "נחמן", "פליגי", "במחיצה", "והוא", "הדין", "במסיפס", "והאי", "דקא", "מיפלגי", "במחיצה", "להודיעך", "כחן", "דבית", "הלל"]
def striking (permit solid : Bool) := permit == solid
def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context72bp4.drop 2).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (solid : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 5 = ["וליפלגי", "במסיפס", "להודיעך", "כחן", "דב\"ש"]) ∧
    (((context72bp4.drop 4).take 5 = ["פליגי", "במחיצה", "והוא", "הדין", "במסיפס"] ∧ (context72bp4.drop 13).take 4 = ["להודיעך", "כחן", "דבית", "הלל"]) ∧ (striking false solid = true ↔ solid = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases solid <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 3 = ["כח", "דהיתרא", "עדיף"]) ∧
    (((context72bp4.drop 4).take 5 = ["פליגי", "במחיצה", "והוא", "הדין", "במסיפס"] ∧ (context72bp4.drop 13).take 4 = ["להודיעך", "כחן", "דבית", "הלל"]) ∧ ((striking true p = true ↔ p = true) ∧ striking true p ≠ striking false p)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WhichPartitionShowsTheGreaterNovelty
