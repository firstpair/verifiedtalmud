import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 9b:18. Beyond pressing him with words every day; flags: nagging, withdrawing. At the end of intercourse she withdrew from under him, adding that pressure to her words. -/
namespace Talmud.DelilahPressedHimToDeath
open Catalog

def words : List String := ["(שופטים", "טז,", "טז)", "ויהי", "כי", "הציקה", "לו", "בדבריה", "כל", "הימים", "ותאלצהו", "מאי", "ותאלצהו", "אמר", "רבי", "יצחק", "דבי", "רבי", "אמי", "בשעת", "גמר", "ביאה", "נשמטה", "מתחתיו"]

abbrev pressure (nagging withdrawing : Bool) := nagging && withdrawing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-of-the-school-of-rabbi-ami» then decide ((words.drop 14).take 5 = ["רבי", "יצחק", "דבי", "רבי", "אמי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yitzhak-of-the-school-of-rabbi-ami» = true ∧
     (words.drop 11).take 8 = ["מאי", "ותאלצהו", "אמר", "רבי", "יצחק", "דבי", "רבי", "אמי"]) ∧
    (pressure true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yitzhak-of-the-school-of-rabbi-ami» = true ∧
     (words.drop 19).take 5 = ["בשעת", "גמר", "ביאה", "נשמטה", "מתחתיו"]) ∧
    (pressure n true = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.DelilahPressedHimToDeath
