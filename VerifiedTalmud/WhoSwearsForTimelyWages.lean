import VerifiedTalmud.Catalog
/-! 112b:1. In the stated timely dispute the worker may swear and collect. Track recovery by the worker and discharge by the employer on the designated oath, leaving failure to swear undecided. Rav Naḥman in Shmuel’s name describes moving the oath from employer to worker. Holding actual swearing fixed, the effect shifts from discharge to recovery. -/
namespace Talmud.WhoSwearsForTimelyWages
open Catalog

def words : List String := ["שכיר", "בזמנו", "נשבע", "ונוטל", "וכו':", "שכיר", "אמאי", "תקינו", "ליה", "רבנן", "למשתבע", "ושקיל"]

def context112bp3 : List String := ["אלא", "אמר", "רב", "נחמן", "אמר", "שמואל", "תקנות", "קבועות", "שנו", "כאן", "שבועה", "דבעל", "הבית", "היא", "ועקרוה", "רבנן", "לשבועה", "דבעל", "הבית", "ושדיוה", "אשכיר", "משום", "כדי", "חייו", "דשכיר", "ומשום", "כדי", "חייו", "דשכיר", "מפסדנא", "ליה", "לבעל", "הבית"]
def wageOutcome (transfer sworn : Bool) := (transfer && sworn, !transfer && sworn)
def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context112bp3.drop 2).take 2 = ["רב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((context112bp3.drop 4).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (s : Bool) :
    ((words.drop 0).take 5 = ["שכיר", "בזמנו", "נשבע", "ונוטל", "וכו':"]) ∧
    (wageOutcome true s = (s,false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 7 = ["שכיר", "אמאי", "תקינו", "ליה", "רבנן", "למשתבע", "ושקיל"]) ∧
    (((context112bp3.drop 14).take 7 = ["ועקרוה", "רבנן", "לשבועה", "דבעל", "הבית", "ושדיוה", "אשכיר"]) ∧ (wageOutcome t true = (t,!t) ∧ wageOutcome t true ≠ wageOutcome (!t) true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WhoSwearsForTimelyWages
