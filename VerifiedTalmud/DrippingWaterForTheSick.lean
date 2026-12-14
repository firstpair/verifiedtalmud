import VerifiedTalmud.Catalog
/-! 104a:15–17. The first flag marks a musical sound; the second selects Rabbah. The first flag marks a sick person; the second marks one who is awake and wants to sleep, so the dripping sounds like humming. -/
namespace Talmud.DrippingWaterForTheSick
open Catalog

def paragraph15 : List String := ["א\"ל", "רבה", "לא", "אסרו", "אלא", "קול", "של", "שיר", "איתיביה", "אביי", "מעלין", "בדיופי", "ומטיפין", "מיארק", "לחולה", "בשבת"]
def paragraph16 : List String := ["לחולה", "אין", "לבריא", "לא", "ה\"ד", "לאו", "דנים", "וקא", "בעי", "דליתער", "ש\"מ", "אולודי", "קלא", "אסיר"]
def paragraph17 : List String := ["לא", "דתיר", "וקא", "בעי", "דלינים", "דמשתמע", "כי", "קלא", "דזמזומי"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev forbiddenSound (musical rabbah : Bool) : Bool := musical || !rabbah
abbrev dripAllowed (sick wantsSleep : Bool) : Bool := sick && wantsSleep

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((words.drop 9).take 1 = ["אביי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 6 = ["לא", "אסרו", "אלא", "קול", "של", "שיר"]) ∧
    (forbiddenSound m true = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 31).take 4 = ["דתיר", "וקא", "בעי", "דלינים"]) ∧
    (dripAllowed true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DrippingWaterForTheSick
