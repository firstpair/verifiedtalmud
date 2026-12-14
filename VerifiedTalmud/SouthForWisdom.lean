import VerifiedTalmud.Catalog
/-! 25b:8. A true flag marks one seeking wisdom and a false flag one seeking wealth. The first speaker is left unlinked. He directs everyone south. -/
namespace Talmud.SouthForWisdom
open Catalog

def words : List String := ["אמר", "רבי", "יצחק", "הרוצה", "שיחכים", "ידרים", "ושיעשיר", "יצפין", "וסימניך", "שלחן", "בצפון", "ומנורה", "בדרום", "ורבי", "יהושע", "בן", "לוי", "אמר", "לעולם", "ידרים", "שמתוך", "שמתחכם", "מתעשר", "שנאמר", "(משלי", "ג,", "טז)", "אורך", "ימים", "בימינה", "בשמאלה", "עושר", "וכבוד"]

abbrev firstSouth (wantsWisdom : Bool) := wantsWisdom
abbrev leviSouth (_wantsWisdom : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 14).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 3).take 5 = ["הרוצה", "שיחכים", "ידרים", "ושיעשיר", "יצפין"]) ∧
    (firstSouth w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 18).take 2 = ["לעולם", "ידרים"]) ∧
    (firstSouth w ≠ leviSouth w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SouthForWisdom
