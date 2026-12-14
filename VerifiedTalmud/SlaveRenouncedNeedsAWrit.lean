import VerifiedTalmud.Catalog
/-! 39a:13. Statuses: 0 still a slave, 1 free yet still needing a bill of manumission, 2 fully free. Ulla reports the ruling in Rabbi Yoḥanan’s name. The first flag marks the master’s renunciation, the second the bill of manumission. Rabbi Yoḥanan points out that Rav too required the bill, so the slave is fully free only with it. -/
namespace Talmud.SlaveRenouncedNeedsAWrit
open Catalog

def words : List String := ["הכי", "קאמר", "ליה", "אמר", "רב", "כוותי", "ואיכא", "דאמרי", "לא", "סיימוה", "קמיה", "א\"ל", "ולא", "אמר", "רב", "צריך", "גט", "שחרור", "ור'", "יוחנן", "לטעמיה", "דאמר", "עולא", "א\"ר", "יוחנן", "המפקיר", "עבדו", "יצא", "לחירות", "וצריך", "גט", "שחרור"]

abbrev status (renounced writ : Bool) : Nat := if !renounced then 0 else if writ then 2 else 1
abbrev fullyFree (renounced writ : Bool) : Bool := status renounced writ == 2

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "כוותי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 2 = ["יוחנן", "לטעמיה"]) else
  if p = «ulla» then decide ((words.drop 21).take 2 = ["דאמר", "עולא"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 25).take 7 = ["המפקיר", "עבדו", "יצא", "לחירות", "וצריך", "גט", "שחרור"]) ∧
    (status true false = 1 ∧ status true true = 2 ∧ status false true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 12).take 6 = ["ולא", "אמר", "רב", "צריך", "גט", "שחרור"]) ∧
    (fullyFree true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SlaveRenouncedNeedsAWrit
