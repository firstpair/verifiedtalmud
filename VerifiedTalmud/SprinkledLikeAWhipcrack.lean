import VerifiedTalmud.Catalog
/-! 15a:14–16. The flags mark that the sprinklings were like the crack of a whip and that the rite was performed at the midpoint of the altar. Rav Yehuda demonstrated it as one who lashes, one stroke downward, not half the blood above and half below. The Gemara suggests tohoro means half, as “noon” is half the day; Rabba bar Sheila rejects this, so there is still no case of blood half above and half below. -/
namespace Talmud.SprinkledLikeAWhipcrack
open Catalog

def paragraph14 : List String := ["כמצליף", "מאי", "כמצליף", "מחוי", "רב", "יהודה", "כמנגדנא"]
def paragraph15 : List String := ["ולא", "והתנן", "הזה", "ממנו", "על", "טהרו", "של", "מזבח", "שבע", "פעמים", "מאי", "לאו", "אפלגיה", "דמזבח", "כדאמרי", "אינשי", "טהר", "טיהרא", "הוא", "פלגא", "דיומא"]
def paragraph16 : List String := ["אמר", "רבה", "בר", "שילא", "לא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev halfAboveHalfBelow (likeWhip midAltar : Bool) : Bool := !likeWhip && midAltar

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 1 = ["יהודה"]) else
  if p = «rabba-bar-sheila» then decide ((words.drop 31).take 1 = ["שילא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     (words.drop 1).take 6 = ["מאי", "כמצליף", "מחוי", "רב", "יהודה", "כמנגדנא"]) ∧
    (halfAboveHalfBelow true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     (words.drop 28).take 5 = ["אמר", "רבה", "בר", "שילא", "לא"]) ∧
    (halfAboveHalfBelow l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SprinkledLikeAWhipcrack
