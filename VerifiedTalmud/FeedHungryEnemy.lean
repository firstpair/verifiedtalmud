import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 15b:13. The flags record hunger and enmity. This checks the condition of the verse only. It does not model Esther’s motive. -/
namespace Talmud.FeedHungryEnemy
open Catalog

def words : List String := ["ר'", "יהושע", "אומר", "מבית", "אביה", "למדה", "שנאמר", "(משלי", "כה,", "כא)", "אם", "רעב", "שונאך", "האכילהו", "לחם", "וגו'", "ר\"מ", "אומר", "כדי", "שלא", "יטול", "עצה", "וימרוד"]

abbrev feed (hungry enemy : Bool) := hungry && enemy

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 1).take 1 = ["יהושע"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 16).take 1 = ["ר\"מ"]) else
  if p = «esther» then decide ((words.drop 5).take 1 = ["למדה"]) else
  if p = «haman» then decide ((words.drop 20).take 3 = ["יטול", "עצה", "וימרוד"]) else
  false

theorem textualCase (h e : Bool) :
    (participant «rabbi-meir» = true ∧
     participant «esther» = true ∧
     participant «haman» = true) ∧
    ((inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 10).take 5 = ["אם", "רעב", "שונאך", "האכילהו", "לחם"]) ∧
    (feed h e = true ↔ h = true ∧ e = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> cases e <;> decide

theorem consequence (e : Bool) :
    (participant «rabbi-meir» = true ∧
     participant «esther» = true ∧
     participant «haman» = true) ∧
    ((inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 3 = ["מבית", "אביה", "למדה"]) ∧
    (feed false e = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.FeedHungryEnemy
