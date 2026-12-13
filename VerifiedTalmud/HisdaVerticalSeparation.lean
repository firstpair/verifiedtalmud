import VerifiedTalmud.Catalog
/-! 25a:6. For the height clause in the teaching supporting Rav Ḥisda, either direction counts. Other conditions including odor are separate. Start at or above the reference level. Increasing the height by one first meets the vertical condition exactly from a difference of nine. -/
namespace Talmud.HisdaVerticalSeparation
open Catalog

def words : List String := ["תניא", "כותיה", "דרב", "חסדא", "לא", "יקרא", "אדם", "ק\"ש", "לא", "כנגד", "צואת", "אדם", "ולא", "כנגד", "צואת", "כלבים", "ולא", "כנגד", "צואת", "חזירים", "ולא", "כנגד", "צואת", "תרנגולים", "ולא", "כנגד", "צואת", "אשפה", "שריחה", "רע", "ואם", "היה", "מקום", "גבוה", "עשרה", "טפחים", "או", "נמוך", "עשרה", "טפחים", "יושב", "בצדו", "וקורא", "ק\"ש", "ואם", "לאו", "מרחיק", "מלא", "עיניו", "וכן", "לתפלה", "ריח", "רע", "שיש", "לו", "עיקר", "מרחיק", "ד'", "אמות", "ממקום", "הריח", "וקורא", "ק\"ש"]

def separate (a b : Nat) := a + 10 ≤ b ∨ b + 10 ≤ a

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 1 = ["חסדא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 33).take 7 = ["גבוה", "עשרה", "טפחים", "או", "נמוך", "עשרה", "טפחים"]) ∧
    (separate a b ↔ separate b a) := by
  refine ⟨by decide, ?_⟩
  unfold separate
  omega

theorem consequence (a b : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 33).take 3 = ["גבוה", "עשרה", "טפחים"] ∧
     (words.drop 44).take 5 = ["ואם", "לאו", "מרחיק", "מלא", "עיניו"]) ∧
    (a ≤ b → ((¬ separate a b ∧ separate a (b+1)) ↔ b = a + 9)) := by
  refine ⟨by decide, ?_⟩
  unfold separate
  omega

end Talmud.HisdaVerticalSeparation
