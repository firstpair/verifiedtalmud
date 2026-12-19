import VerifiedTalmud.Catalog
/-! 148b:19. For these two lists the Mishnah distinguishes oral counting from consulting the written list. Model an intentional comparison of household portions by size. Separately, distinguish the permitted sacred-food draw on a festival from the excluded draw for portions. -/
namespace Talmud.CountingGuestsAndDrawingLots
open Catalog

def words : List String := ["מתני׳", "מונה", "אדם", "את", "אורחיו", "ואת", "פרפרותיו", "מפיו", "אבל", "לא", "מן", "הכתב", "מפיס", "אדם", "עם", "בניו", "ועם", "בני", "ביתו", "על", "השולחן", "ובלבד", "שלא", "יתכוין", "לעשות", "מנה", "גדולה", "כנגד", "מנה", "קטנה", "ומטילין", "חלשין", "על", "הקדשים", "ביו\"ט", "אבל", "לא", "על", "המנות:"]

def permittedCount (written : Bool) := !written
def householdDraw (a b : Nat) := decide (a = b)
def festivalDraw (individualPortions : Bool) := !individualPortions

theorem textualCase (written : Bool) :
    ((words.drop 1).take 11 = ["מונה", "אדם", "את", "אורחיו", "ואת", "פרפרותיו", "מפיו", "אבל", "לא", "מן", "הכתב"]) ∧
    (permittedCount written = true ↔ written = false) := by
  refine ⟨by decide, ?_⟩
  cases written <;> decide

theorem consequence (a b : Nat) :
    ((words.drop 12).take 4 = ["מפיס", "אדם", "עם", "בניו"] ∧
     (words.drop 21).take 9 = ["ובלבד", "שלא", "יתכוין", "לעשות", "מנה", "גדולה", "כנגד", "מנה", "קטנה"] ∧
     (words.drop 32).take 7 = ["על", "הקדשים", "ביו\"ט", "אבל", "לא", "על", "המנות:"]) ∧
    ((householdDraw a b = true ↔ a = b) ∧ festivalDraw false = true ∧ festivalDraw true = false) := by
  refine ⟨by decide, ?_⟩
  simp [householdDraw, festivalDraw]

end Talmud.CountingGuestsAndDrawingLots
