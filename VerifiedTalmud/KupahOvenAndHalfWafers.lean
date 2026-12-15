import VerifiedTalmud.Catalog
/-! 63a:9–10. The first flag marks Rabbi Yehuda’s view, the second baking on a kupaḥ. He allows it; the first tanna does not. The first flag marks Rabbi Shimon’s view, the second half and half. He permits it as one offering. -/
namespace Talmud.KupahOvenAndHalfWafers
open Catalog

def paragraph9 : List String := ["מתני׳", "הרי", "עלי", "בתנור", "לא", "יביא", "מאפה", "כופח", "ולא", "מאפה", "רעפים", "ומאפה", "יורות", "הערביים", "ר'", "יהודה", "אומר", "רצה", "מביא", "מאפה", "כופח"]
def paragraph10 : List String := ["הרי", "עלי", "מנחת", "מאפה", "לא", "יביא", "מחצה", "חלות", "ומחצה", "רקיקין", "רבי", "שמעון", "מתיר", "מפני", "שהוא", "קרבן", "אחד:"]

def words : List String := paragraph9 ++ paragraph10
abbrev kupahOk (yehudaView onKupah : Bool) : Bool := !onKupah || yehudaView
abbrev mixedOk (shimonView halfAndHalf : Bool) : Bool := !halfAndHalf || shimonView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 2 = ["ר'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 31).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (y k : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 4 = ["רצה", "מביא", "מאפה", "כופח"]) ∧
    (kupahOk y k = true ↔ k = false ∨ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases k <;> decide

theorem consequence (s h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 31).take 6 = ["רבי", "שמעון", "מתיר", "מפני", "שהוא", "קרבן"]) ∧
    (mixedOk s h = true ↔ h = false ∨ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

end Talmud.KupahOvenAndHalfWafers
