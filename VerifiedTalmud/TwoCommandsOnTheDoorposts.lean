import VerifiedTalmud.Catalog
/-! 44a:19–20. The two occurrences of the command to write are counted separately for a doorway requiring a mezuza. The second field records whom Reish Lakish includes in his statement about longevity. It tracks wearing tefillin independently of the mezuza count. -/
namespace Talmud.TwoCommandsOnTheDoorposts
open Catalog

def paragraph19 : List String := ["כל", "שאין", "לו", "מזוזה", "בפתחו", "עובר", "בשני", "עשה", "וכתבתם", "וכתבתם"]
def paragraph20 : List String := ["ואמר", "ר\"ל", "כל", "המניח", "תפילין", "מאריך", "ימים", "שנאמר"]

def words : List String := paragraph19 ++ paragraph20
abbrev missed299 (present : Bool) := if present then 0 else 2
abbrev claims299 (door tefillin : Bool) := (missed299 door,tefillin)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 11).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 10 = ["כל", "שאין", "לו", "מזוזה", "בפתחו", "עובר", "בשני", "עשה", "וכתבתם", "וכתבתם"]) ∧
    (missed299 m = 2 ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 10).take 7 = ["ואמר", "ר\"ל", "כל", "המניח", "תפילין", "מאריך", "ימים"]) ∧
    (claims299 false t = (2,true) ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoCommandsOnTheDoorposts
