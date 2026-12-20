import VerifiedTalmud.Catalog
/-! 11a:4. Take Rav Yosef’s branches and the teaching’s dry stones as examples of ordinary construction. On these examples a professional finish defeats permission even if the same materials are present. Follow the Gemara’s clarification that the hand or foot imitates a roller. Compare including a separate tool method with that reading, treating each flag as availability of a method. -/
namespace Talmud.OrdinaryWorkOnTheRoof
open Catalog

def words : List String := ["מתני׳", "עושין", "מעקה", "לגג", "ולמרפסת", "מעשה", "הדיוט", "אבל", "לא", "מעשה", "אומן", "שפין", "את", "הסדקין", "ומעגילין", "אותן", "במעגילה", "ביד", "וברגל", "אבל", "לא", "במחלצים"]
def context11ap7 : List String := ["גמ׳", "היכי", "דמי", "מעשה", "הדיוט", "רב", "יוסף", "אמר", "בהוצא", "ודפנא", "במתניתא", "תנא", "צר", "בצרור", "ואינו", "טח", "בטיט:"]
def context11ap8 : List String := ["שפין", "את", "הסדקין", "ומעגילין", "אותן", "במעגילה:", "השתא", "במעגילה", "אמרת", "שרי", "ביד", "וברגל", "מיבעיא", "הכי", "קאמר", "שפין", "את", "הסדקין", "ומעגילין", "אותן", "כעין", "מעגילה", "ביד", "וברגל", "אבל", "לא", "במחלצים:"]


def permittedBarrier (branches dryStone professional : Bool) :=
  (branches || dryStone) && !professional
def likeRoller (hand foot : Bool) := hand || foot

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context11ap7.drop 5).take 5 = ["רב", "יוסף", "אמר", "בהוצא", "ודפנא"]) else
  false

theorem railing (a b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (context11ap7.drop 12).take 5 = ["צר", "בצרור", "ואינו", "טח", "בטיט:"] ∧
     (words.drop 1).take 10 = ["עושין", "מעקה", "לגג", "ולמרפסת", "מעשה", "הדיוט", "אבל", "לא", "מעשה", "אומן"]) ∧
    (permittedBarrier a b true = false ∧ (permittedBarrier a b false = true ↔ a = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem smoothing (h f tool : Bool) :
    ((context11ap8.drop 20).take 7 = ["כעין", "מעגילה", "ביד", "וברגל", "אבל", "לא", "במחלצים:"] ∧
     (words.drop 14).take 8 = ["ומעגילין", "אותן", "במעגילה", "ביד", "וברגל", "אבל", "לא", "במחלצים"]) ∧
    ((likeRoller h f || tool) ≠ likeRoller h f ↔ tool = true ∧ h = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> cases tool <;> decide

end Talmud.OrdinaryWorkOnTheRoof
