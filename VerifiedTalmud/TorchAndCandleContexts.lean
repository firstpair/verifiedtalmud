import VerifiedTalmud.Catalog
/-! 8a:4. Rava’s preference for a torch at havdala fixes the second coordinate only. With that preference fixed, disagreement about a torch for searching remains detectable. Even granting the candle and torch comparison and the preference at havdala, a universal transfer of the preference to searching requires an extra premise. The two choices can differ. -/
namespace Talmud.TorchAndCandleContexts
open Catalog

def words : List String := ["ואבוקה", "לא", "והאמר", "רבא", "מאי", "דכתיב", "(חבקוק", "ג,", "ד)", "ונוגה", "כאור", "תהיה", "קרנים", "מידו", "לו", "ושם", "חביון", "עוזו", "למה", "צדיקים", "דומין", "בפני", "שכינה", "כנר", "בפני", "האבוקה", "ואמר", "רבא", "אבוקה", "להבדלה", "מצוה", "מן", "המובחר"]

def choices (search havdalah : Bool) := (search,havdalah)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 26).take 7 = ["ואמר", "רבא", "אבוקה", "להבדלה", "מצוה", "מן", "המובחר"] ∧
     (words.drop 0).take 2 = ["ואבוקה", "לא"]) ∧
    (choices a true ≠ choices b true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 18).take 8 = ["למה", "צדיקים", "דומין", "בפני", "שכינה", "כנר", "בפני", "האבוקה"] ∧
     (words.drop 28).take 5 = ["אבוקה", "להבדלה", "מצוה", "מן", "המובחר"]) ∧
    (¬∀ s h, (choices s h).2 = true → (choices s h).1 = true) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact Bool.false_ne_true (h false true rfl)

end Talmud.TorchAndCandleContexts
