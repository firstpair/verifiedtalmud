import VerifiedTalmud.Catalog
import VerifiedTalmud.WhatDamageFamiliesShare
/-! 4b:4. Test Rav Zevid’s proposed identification of Maveh with Fire. Count Pit once. If Fire is counted once, reaching four requires splitting Ox into two. In the mishna’s comparison Maveh belongs to the living pair and is contrasted with Fire. Changing the count cannot give Fire that property or make it a distinct comparator. -/
namespace Talmud.CanMavehMeanFire
open Catalog

def words : List String := ["וכי", "תימא", "תנא", "שור", "דאית", "ביה", "תרתי", "אי", "הכי", "לא", "זה", "וזה", "שיש", "בהן", "רוח", "חיים", "אש", "מאי", "רוח", "חיים", "אית", "ביה", "ותו", "מאי", "כהרי", "האש"]
def context4bp3 : List String := ["מתקיף", "לה", "רב", "זביד", "ואימא", "מבעה", "זה", "האש", "דכי", "כתיב", "תבעה", "באש", "הוא", "דכתיב", "אי", "הכי", "מאי", "המבעה", "וההבער", "וכי", "תימא", "פרושי", "קמפרש", "אי", "הכי", "ארבעה", "שלשה", "הוו"]


def entries (same splitOx : Bool) : Nat :=
  (if splitOx then 2 else 1) + 1 + (if same then 1 else 2)
def fitsContrast (m : WhatDamageFamiliesShare.Cause) :=
  WhatDamageFamiliesShare.alive m && !WhatDamageFamiliesShare.alive .fire

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((context4bp3.drop 0).take 4 = ["מתקיף", "לה", "רב", "זביד"]) else
  false

theorem count (splitOx : Bool) :
    (inPassage «rav-zevid» = true ∧
     (context4bp3.drop 23).take 5 = ["אי", "הכי", "ארבעה", "שלשה", "הוו"] ∧
     (words.drop 0).take 7 = ["וכי", "תימא", "תנא", "שור", "דאית", "ביה", "תרתי"]) ∧
    ((entries true splitOx = 4 ↔ splitOx = true) ∧ entries false false = 4) := by
  refine ⟨by decide, ?_⟩
  cases splitOx <;> decide

theorem contrast :
    (inPassage «rav-zevid» = true ∧
     (words.drop 16).take 10 = ["אש", "מאי", "רוח", "חיים", "אית", "ביה", "ותו", "מאי", "כהרי", "האש"]) ∧
    (fitsContrast .maveh = true ∧ fitsContrast .fire = false ∧ entries true true = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CanMavehMeanFire
