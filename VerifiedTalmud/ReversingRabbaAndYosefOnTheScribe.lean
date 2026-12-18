import VerifiedTalmud.Catalog
/-! 67b:1. Gittin 67a:14 lists Rabba first and Yosef second in the final pair. Record validity first and permission to proceed prospectively second. The variant exchanges their positions. Under either reading both accept validity and exactly one permits proceeding. The flag selects the reversed attribution. -/
namespace Talmud.ReversingRabbaAndYosefOnTheScribe
open Catalog

def words : List String := ["ואיכא", "דאפיך", "להו:"]

def context67ap14 : List String := ["רב", "נחמן", "אמר", "כשר", "ולא", "תעשה", "רב", "ששת", "אמר", "כשר", "ותעשה", "רבה", "אמר", "כשר", "ולא", "תעשה", "רב", "יוסף", "אמר", "כשר", "ותעשה"]
abbrev verdict1960 (reverse yosef : Bool) := (true, yosef != reverse)
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context67ap14.drop 11).take 5 = ["רבה", "אמר", "כשר", "ולא", "תעשה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context67ap14.drop 16).take 5 = ["רב", "יוסף", "אמר", "כשר", "ותעשה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 3 = ["ואיכא", "דאפיך", "להו:"]) ∧
    ((verdict1960 true y).1 = (verdict1960 false y).1 ∧ (verdict1960 true y).2 ≠ (verdict1960 false y).2) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 1).take 2 = ["דאפיך", "להו:"]) ∧
    ((verdict1960 r true).1 = true ∧ (verdict1960 r false).1 = true ∧ (verdict1960 r true).2 = (!(verdict1960 r false).2)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReversingRabbaAndYosefOnTheScribe
