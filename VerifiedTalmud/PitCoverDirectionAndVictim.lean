import VerifiedTalmud.Catalog
/-! 52a:6, 52a:7, 52a:8, 52a:9. The second partner who sees it open must supply an adequate cover. Record his omission alone, leaving the first partner’s period of exemption to the dispute of Rav, Shmuel and Rabbi Yoḥanan. Use Rav’s literal reading of direction. Fix an otherwise chargeable animal and hold the startling noise constant. For the chargeable direction compare the broken or torn equipment with each of the two named animals. Record the death cases listed in the mishna. Include the impaired or very young ox. Group the human examples by the two pairs specified. -/
namespace Talmud.PitCoverDirectionAndVictim
open Catalog

def paragraph6 : List String := ["מתני׳", "כסהו", "הראשון", "ובא", "השני", "ומצאו", "מגולה", "ולא", "כסהו", "השני", "חייב", "כסהו", "כראוי", "ונפל", "לתוכו", "שור", "או", "חמור", "ומת", "פטור", "לא", "כסהו", "כראוי", "ונפל", "לתוכו", "שור", "או", "חמור", "ומת", "חייב"]
def paragraph7 : List String := ["נפל", "לפניו", "מקול", "הכרייה", "חייב", "לאחריו", "מקול", "הכרייה", "פטור"]
def paragraph8 : List String := ["נפל", "לתוכו", "שור", "וכליו", "ונשתברו", "חמור", "וכליו", "ונתקרעו", "חייב", "על", "הבהמה", "ופטור", "על", "הכלים"]
def paragraph9 : List String := ["נפל", "לתוכו", "שור", "חרש", "שוטה", "וקטן", "חייב", "בן", "או", "בת", "עבד", "או", "אמה", "פטור:"]
def context52ap10 : List String := ["גמ׳", "וראשון", "עד", "אימת", "מיפטר", "אמר", "רב", "בכדי", "שידע", "ושמואל", "אמר", "בכדי", "שיודיעוהו", "ורבי", "יוחנן", "אמר", "בכדי", "שיודיעוהו", "וישכור", "פועלים", "ויכרות", "ארזים", "ויכסנו:"]
def context52bp15 : List String := ["נפל", "לפניו", "כו':", "אמר", "רב", "לפניו", "לפניו", "ממש", "לאחריו", "אחריו", "ממש"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9

inductive Fallen where
  | ox | donkey | equipment | impairedOx | child | servant
  deriving DecidableEq
def omission (foundOpen adequate : Bool) := foundOpen && !adequate
def coveredLoss (forward : Bool) (kind : Fallen) :=
  forward && match kind with
  | .ox | .donkey | .impairedOx => true
  | _ => false

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context52ap10.drop 5).take 2 = ["אמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((context52ap10.drop 9).take 2 = ["ושמואל", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context52ap10.drop 13).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  false

theorem second (adequate : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 10 = ["כסהו", "הראשון", "ובא", "השני", "ומצאו", "מגולה", "ולא", "כסהו", "השני", "חייב"] ∧
     (words.drop 20).take 10 = ["לא", "כסהו", "כראוי", "ונפל", "לתוכו", "שור", "או", "חמור", "ומת", "חייב"]) ∧
    ((omission true adequate = true ↔ adequate = false) ∧ omission false adequate = false) := by
  refine ⟨by decide, ?_⟩
  cases adequate <;> decide

theorem noise (front : Bool) :
    (inPassage «rav» = true ∧
     (context52bp15.drop 5).take 6 = ["לפניו", "לפניו", "ממש", "לאחריו", "אחריו", "ממש"] ∧
     (words.drop 30).take 9 = ["נפל", "לפניו", "מקול", "הכרייה", "חייב", "לאחריו", "מקול", "הכרייה", "פטור"]) ∧
    (coveredLoss front .ox = front ∧ coveredLoss front .ox ≠ coveredLoss (!front) .ox) := by
  refine ⟨by decide, ?_⟩
  cases front <;> decide

theorem cargo (front : Bool) :
    ((words.drop 47).take 6 = ["חייב", "על", "הבהמה", "ופטור", "על", "הכלים"]) ∧
    ((coveredLoss front .ox = coveredLoss front .donkey) ∧ (coveredLoss front .donkey ≠ coveredLoss front .equipment ↔ front = true)) := by
  refine ⟨by decide, ?_⟩
  cases front <;> decide

theorem persons :
    ((words.drop 55).take 12 = ["שור", "חרש", "שוטה", "וקטן", "חייב", "בן", "או", "בת", "עבד", "או", "אמה", "פטור:"]) ∧
    (coveredLoss true .impairedOx = coveredLoss true .ox ∧ coveredLoss true .impairedOx = true ∧ coveredLoss true .child = false ∧ coveredLoss true .servant = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PitCoverDirectionAndVictim
