import VerifiedTalmud.Catalog
/-! 59b:11–13. A true flag marks a competent agent, in which case the agent and not the sender is liable in court. The model tracks only whether a human court holds someone liable. A true flag marks that the wind and not a person fanned it. -/
namespace Talmud.FireSentAndFanned
open Catalog

def paragraph11 : List String := ["מתני׳", "השולח", "את", "הבערה", "ביד", "חרש", "שוטה", "וקטן", "פטור", "בדיני", "אדם", "וחייב", "בדיני", "שמים", "שלח", "ביד", "פקח", "הפקח", "חייב"]
def paragraph12 : List String := ["אחד", "הביא", "את", "האור", "ואחד", "הביא", "את", "העצים", "המביא", "את", "העצים", "חייב", "אחד", "הביא", "את", "העצים", "ואחד", "הביא", "את", "האור", "המביא", "את", "האור", "חייב"]
def paragraph13 : List String := ["בא", "אחר", "וליבה", "המלבה", "חייב", "ליבתה", "הרוח", "כולן", "פטורין:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev humanLiable (competent : Bool) := competent
abbrev heavenLiable (_competent : Bool) := true
abbrev fannerLiable (wind : Bool) := !wind

theorem textualCase (c : Bool) :
    ((words.drop 8).take 6 = ["פטור", "בדיני", "אדם", "וחייב", "בדיני", "שמים"]) ∧
    (humanLiable c ≠ heavenLiable c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w : Bool) :
    ((words.drop 48).take 4 = ["ליבתה", "הרוח", "כולן", "פטורין:"]) ∧
    (fannerLiable w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.FireSentAndFanned
