import VerifiedTalmud.Catalog
/-! 56a:1. Continue the hide list from 55b:22, where Rabbi Shimon ben Yehuda reports Rabbi Shimon. The aligned explanation connects it to Rabbi Yoḥanan’s distinction. Record fitness, piggul and liability in that order for the two stated intentions. Assume a qualifying amount and all other conditions for liability. Late intent refers to the designated time, with the other branch representing a wrong location. -/
namespace Talmud.TheHidesAndTwoKindsOfIntent
open Catalog

def words : List String := ["להביא", "עור", "בית", "הבושת", "חוץ", "למקומו", "פסול", "ואין", "בו", "כרת", "חוץ", "לזמנו", "פיגול", "וחייבים", "עליו", "כרת:"]

abbrev outcome1632 (late eats : Bool) := (false,late,late && eats)
def inPassage (p : Person) : Bool := [«rabbi-shimon-b-yehudah»,«shimon-bar-yochai»,«rabbi-yochanan-b-napacha»].contains p

theorem textualCase (e : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 6 = ["חוץ", "למקומו", "פסול", "ואין", "בו", "כרת"] ∧
     (words.drop 10).take 6 = ["חוץ", "לזמנו", "פיגול", "וחייבים", "עליו", "כרת:"]) ∧
    ((outcome1632 false e).1 = (outcome1632 true e).1 ∧ (outcome1632 false e).2.1 ≠ (outcome1632 true e).2.1) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (t e : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["להביא", "עור", "בית", "הבושת"] ∧
     (words.drop 10).take 6 = ["חוץ", "לזמנו", "פיגול", "וחייבים", "עליו", "כרת:"]) ∧
    ((outcome1632 t e).2.2 = true ↔ t = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases e <;> decide

end Talmud.TheHidesAndTwoKindsOfIntent
