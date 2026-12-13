import VerifiedTalmud.Catalog
/-! 3b:18. Rabbi Shimon ben Lakish describes judgment and healing through the same sun. For the two classes explicitly contrasted, exactly one of the two effects is assigned to each. Exchanging the two classes in this account exchanges judgment and healing. The ordered pair records those effects in that order. -/
namespace Talmud.OneSunTwoOutcomes
open Catalog

def words : List String := ["ואיבעית", "אימא", "לעולם", "הבא", "כדרשב\"ל", "דאמר", "רבי", "שמעון", "בן", "לקיש", "אין", "גיהנם", "לעתיד", "לבא", "אלא", "הקדוש", "ברוך", "הוא", "מוציא", "חמה", "מנרתיקה", "ומקדיר", "רשעים", "נידונין", "בה", "וצדיקים", "מתרפאין", "בה", "רשעים", "נידונין"]

def effects (righteous : Bool) := (!righteous, righteous)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 4 = ["רבי", "שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 18).take 10 = ["מוציא", "חמה", "מנרתיקה", "ומקדיר", "רשעים", "נידונין", "בה", "וצדיקים", "מתרפאין", "בה"]) ∧
    ((effects r).1 ≠ (effects r).2) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 22).take 6 = ["רשעים", "נידונין", "בה", "וצדיקים", "מתרפאין", "בה"]) ∧
    (effects (!r) = ((effects r).2, (effects r).1)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.OneSunTwoOutcomes
