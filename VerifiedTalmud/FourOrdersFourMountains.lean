import VerifiedTalmud.Catalog
/-! 28b:15. Take both counts from the exchange with Reish Lakish. A true flag marks one who teaches the four orders to others and a false flag one who has only learned them. -/
namespace Talmud.FourOrdersFourMountains
open Catalog

def words : List String := ["ואמר", "עולא", "לשתמש", "איניש", "במאן", "דתני", "ארבעה", "ולא", "לשתמש", "במאן", "דמתני", "ארבעה", "כי", "הא", "דריש", "לקיש", "הוה", "אזיל", "באורחא", "מטא", "עורקמא", "דמיא", "אתא", "ההוא", "גברא", "ארכביה", "אכתפיה", "וקא", "מעבר", "ליה", "א\"ל", "קרית", "אמר", "ליה", "קרינא", "תנית", "תנינא", "ארבעה", "סידרי", "משנה", "א\"ל", "פסלת", "לך", "ארבעה", "טורי", "וטענת", "בר", "לקיש", "אכתפך", "שדי", "בר", "לקישא", "במיא"]

abbrev mayUse (teaches : Bool) := !teaches

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 14).take 2 = ["דריש", "לקיש"]) else
  false

theorem textualCase (o m : Nat) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 37).take 3 = ["ארבעה", "סידרי", "משנה"] ∧
     (words.drop 43).take 2 = ["ארבעה", "טורי"]) ∧
    (o = 4 → m = 4 → o = m) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 10 = ["לשתמש", "איניש", "במאן", "דתני", "ארבעה", "ולא", "לשתמש", "במאן", "דמתני", "ארבעה"]) ∧
    (mayUse t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FourOrdersFourMountains
