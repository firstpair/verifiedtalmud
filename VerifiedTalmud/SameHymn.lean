import VerifiedTalmud.Catalog
import VerifiedTalmud.SongAccounts
/-! 108a:4 and 92b:3. The closing punctuation in 108a differs. Compare the text of the quotation, not the speakers’ general positions. The Hebrew word for the underworld in this verse is not a king’s name. -/
namespace Talmud.SameHymn
open Catalog

def ending : List String := ["ה'", "ממית", "ומחיה", "מוריד", "שאול", "ויעל:"]

def unpunctuate (w : String) := w.toList.filter (· != ':')
theorem rawDifference :
    ending ≠ SongAccounts.song «rabbi-yehoshua-b-hananyah» ∧ ending.take 5 = (SongAccounts.song «rabbi-yehoshua-b-hananyah»).take 5 := by decide
theorem reuse :
    ending.map unpunctuate = (SongAccounts.song «rabbi-yehoshua-b-hananyah»).map unpunctuate ∧
    ending.map unpunctuate ≠ (SongAccounts.song «rabbi-eliezer-b-hyrcanus»).map unpunctuate := by decide
theorem select (p : Person) (h : p = «rabbi-eliezer-b-hyrcanus» ∨ p = «rabbi-yehoshua-b-hananyah») :
    (SongAccounts.song p).map unpunctuate = ending.map unpunctuate ↔ p = «rabbi-yehoshua-b-hananyah» := by
  rcases h with rfl|rfl <;> decide

end Talmud.SameHymn
