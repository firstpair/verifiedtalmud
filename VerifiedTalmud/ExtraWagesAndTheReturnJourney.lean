import VerifiedTalmud.Catalog
/-! 83a:15–16. The employer cites longer hours while the workers cite better work. Both explanations fit the premium, so it alone cannot establish longer hours. The attribution closes 83a. Use the continuation on 83b for his division of the commute. Outbound time counts toward paid time while return time belongs to the worker. -/
namespace Talmud.ExtraWagesAndTheReturnJourney
open Catalog

def paragraph15 : List String := ["גמ׳", "פשיטא", "לא", "צריכא", "דטפא", "להו", "אאגרייהו", "מהו", "דתימא", "אמר", "להו", "הא", "דטפאי", "לכו", "אאגרייכו", "אדעתא", "דמקדמיתו", "ומחשכיתו", "בהדאי", "קא", "משמע", "לן", "דאמרו", "ליה", "האי", "דטפת", "לן", "אדעתא", "דעבדינן", "לך", "עבידתא", "שפירתא"]
def paragraph16 : List String := ["אמר", "ריש", "לקיש"]

def words : List String := paragraph15 ++ paragraph16
abbrev premium144 (longer better : Bool) := longer || better
abbrev paid144 (outbound workTime _homeward : Nat) := outbound + workTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 33).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 4 = ["אדעתא", "דמקדמיתו", "ומחשכיתו", "בהדאי"] ∧
     (words.drop 27).take 5 = ["אדעתא", "דעבדינן", "לך", "עבידתא", "שפירתא"]) ∧
    (premium144 true false = premium144 false true ∧ ¬ (∀ l b, premium144 l b = true → l = true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (out work back : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 32).take 3 = ["אמר", "ריש", "לקיש"]) ∧
    (paid144 out work back + back = out + work + back ∧ paid144 out work back = paid144 out work 0) := by
  refine ⟨by decide, ?_⟩
  unfold paid144; omega

end Talmud.ExtraWagesAndTheReturnJourney
