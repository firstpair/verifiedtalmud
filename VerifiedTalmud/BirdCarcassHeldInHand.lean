import VerifiedTalmud.Catalog
/-! 105a:14–15. Code an olive-bulk as 1 and an egg-bulk as 2. Place 0 is the ground, place 1 the hand, place 2 the mouth. The question, put to Rabbi Ḥiyya bar Abba on Rabbi Meir’s view, is whether the carcass of a kosher bird defiles food at an olive-bulk. The asker, Rabbi Abba bar Shmuel, has no catalog entry. On the ground it needs an egg-bulk; in the mouth an olive-bulk suffices. Only flesh held in the hand is in doubt. -/
namespace Talmud.BirdCarcassHeldInHand
open Catalog

def paragraph14 : List String := ["בעא", "מיניה", "רבי", "אבא", "בר", "שמואל", "מרבי", "חייא", "בר", "אבא", "נבלת", "עוף", "טהור", "לר'", "מאיר", "מהו", "שיטמא", "בכזית"]
def paragraph15 : List String := ["דמחתא", "לארעא", "לא", "תיבעי", "לך", "דנקיט", "בפומיה", "לא", "תיבעי", "לך", "כי", "תיבעי", "לך", "דנקיט", "ליה", "בידיה", "מחוסר", "קריבה", "כמחוסר", "מעשה", "דמי", "או", "לא"]

def words : List String := paragraph14 ++ paragraph15
abbrev measure (place : Nat) : Nat := if place = 2 then 1 else 2
abbrev settled (place : Nat) : Bool := place != 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 7).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-meir» then decide ((words.drop 14).take 1 = ["מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 3 = ["נבלת", "עוף", "טהור"] ∧
     (words.drop 15).take 3 = ["מהו", "שיטמא", "בכזית"]) ∧
    (measure 2 < measure 0 ∧ measure 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 16 = ["דמחתא", "לארעא", "לא", "תיבעי", "לך", "דנקיט", "בפומיה", "לא", "תיבעי", "לך", "כי", "תיבעי", "לך", "דנקיט", "ליה", "בידיה"]) ∧
    (settled 0 = true ∧ settled 2 = true ∧ settled 1 = false ∧ measure 0 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdCarcassHeldInHand
