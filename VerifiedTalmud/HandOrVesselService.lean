import VerifiedTalmud.Catalog
/-! 11a:15–16. A true flag means a service vessel was used. Code the right hand as zero and the left as one, following the explanation by Rav Yehuda son of Rabbi Ḥiyya. -/
namespace Talmud.HandOrVesselService
open Catalog

def paragraph15 : List String := ["לכי", "אידך", "דרבי", "שמעון", "דתנן", "שלא", "בכלי", "שרת", "פסולה", "ורבי", "שמעון", "מכשיר"]
def paragraph16 : List String := ["ואמר", "רב", "יהודה", "בריה", "דרבי", "חייא", "מ\"ט", "דר\"ש", "אמר", "קרא", "קדש", "קדשים", "היא", "כחטאת", "וכאשם", "בא", "לעובדה", "ביד", "עובדה", "בימין", "כחטאת", "בכלי", "עובדה", "בשמאל", "כאשם"]

def words : List String := paragraph15 ++ paragraph16
abbrev firstValid (vessel : Bool) := vessel
abbrev shimonValid (_vessel : Bool) := true
abbrev handUsed (byHand : Bool) : Nat := if byHand then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 3 = ["ורבי", "שמעון", "מכשיר"]) else
  if p = «yehudah-b-hiyya» then decide ((words.drop 14).take 4 = ["יהודה", "בריה", "דרבי", "חייא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «yehudah-b-hiyya» = true ∧
     (words.drop 5).take 7 = ["שלא", "בכלי", "שרת", "פסולה", "ורבי", "שמעון", "מכשיר"]) ∧
    (firstValid v ≠ shimonValid v ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «yehudah-b-hiyya» = true ∧
     (words.drop 27).take 10 = ["בא", "לעובדה", "ביד", "עובדה", "בימין", "כחטאת", "בכלי", "עובדה", "בשמאל", "כאשם"]) ∧
    (handUsed a = handUsed b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HandOrVesselService
