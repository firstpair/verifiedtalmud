import VerifiedTalmud.Catalog
/-! 32b:22. The inference concerns Rosh Hashanah. Abahu’s account invokes judgment and the open books for both days. The predicate records only this reason for omission. -/
namespace Talmud.AbahuAndTheOpenBooks
open Catalog

def words : List String := ["מדקאמר", "בשעת", "הלל", "מכלל", "דבראש", "השנה", "ליכא", "הלל", "מ\"ט", "אמר", "רבי", "אבהו", "אמרו", "מלאכי", "השרת", "לפני", "הקב\"ה", "רבש\"ע", "מפני", "מה", "אין", "ישראל", "אומרים", "שירה", "לפניך", "בר\"ה", "וביום", "הכפורים", "אמר", "להם", "אפשר", "מלך", "יושב", "על", "כסא", "דין", "וספרי", "חיים", "וספרי", "מתים", "פתוחין", "לפניו", "וישראל", "אומרים", "שירה:"]

abbrev omitSong (newYear atonement : Bool) := newYear || atonement

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 10).take 2 = ["רבי", "אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 3).take 5 = ["מכלל", "דבראש", "השנה", "ליכא", "הלל"]) ∧
    (omitSong true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n a : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 25).take 3 = ["בר\"ה", "וביום", "הכפורים"] ∧
     (words.drop 36).take 6 = ["וספרי", "חיים", "וספרי", "מתים", "פתוחין", "לפניו"]) ∧
    (omitSong n a = omitSong a n ∧ omitSong false true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases a <;> decide

end Talmud.AbahuAndTheOpenBooks
