import VerifiedTalmud.Catalog
/-! 4b:2–3. Rav Mari: “maveh” is water, from “fire boils (tiveh) water”. The Gemara answers that the verse says fire boils, not water bubbles. Rav Zevid: “maveh” is fire. Then the mishna’s list of maveh and fire would name fire twice, leaving three primary categories instead of four. The flag marks a separate category of fire. -/
namespace Talmud.MavehAsWaterOrAsFire
open Catalog

def paragraph2 : List String := ["מתקיף", "לה", "רב", "מרי", "ואימא", "מבעה", "זה", "המים", "כדכתיב", "(ישעיהו", "סד,", "א)", "כקדוח", "אש", "המסים", "מים", "תבעה", "אש", "מי", "כתיב", "מים", "נבעו", "תבעה", "אש", "כתיב"]
def paragraph3 : List String := ["מתקיף", "לה", "רב", "זביד", "ואימא", "מבעה", "זה", "האש", "דכי", "כתיב", "תבעה", "באש", "הוא", "דכתיב", "אי", "הכי", "מאי", "המבעה", "וההבער", "וכי", "תימא", "פרושי", "קמפרש", "אי", "הכי", "ארבעה", "שלשה", "הוו"]

def words : List String := paragraph2 ++ paragraph3
abbrev categories (separateFire : Bool) : Nat := if separateFire then 4 else 3

def inPassage (p : Person) : Bool :=
  if p = «rav-mari» then decide ((words.drop 0).take 4 = ["מתקיף", "לה", "רב", "מרי"]) else
  if p = «rav-zevid» then decide ((words.drop 25).take 4 = ["מתקיף", "לה", "רב", "זביד"]) else
  false

theorem textualCase  :
    (inPassage «rav-mari» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 4).take 4 = ["ואימא", "מבעה", "זה", "המים"]) ∧
    (categories true = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-mari» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 29).take 4 = ["ואימא", "מבעה", "זה", "האש"]) ∧
    (categories false = 3 ∧ categories false ≠ categories true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MavehAsWaterOrAsFire
