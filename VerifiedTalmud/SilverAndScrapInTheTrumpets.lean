import VerifiedTalmud.Catalog
/-! 28a:17–18. The first field records conformity to the initial requirement of a silver ingot. The second records validity after manufacture. The indispensable beaten-work condition is restricted to the menorah. Silver remains necessary for trumpets regardless of the form of the material. -/
namespace Talmud.SilverAndScrapInTheTrumpets
open Catalog

def paragraph17 : List String := ["מקשה", "דסיפא", "למאי", "אתא", "למעוטי", "חצוצרות", "דתניא", "חצוצרות", "היו", "באים", "מן", "העשת", "מן", "הכסף", "עשאם", "מן", "הגרוטאות", "כשרים", "משאר", "מיני", "מתכות", "פסולים"]
def paragraph18 : List String := ["ומאי", "שנא", "משאר", "מיני", "מתכות", "פסולים", "דכתיב", "כסף", "והויה", "מן", "הגרוטאות", "נמי", "מקשה", "והויה", "מיעט", "רחמנא", "גבי", "מנורה", "מקשה", "היא", "היא", "ולא", "חצוצרות"]

def words : List String := paragraph17 ++ paragraph18
abbrev trumpets296 (silver scrap : Bool) := (silver && !scrap,silver)

theorem textualCase  :
    ((words.drop 7).take 11 = ["חצוצרות", "היו", "באים", "מן", "העשת", "מן", "הכסף", "עשאם", "מן", "הגרוטאות", "כשרים"]) ∧
    (trumpets296 true true = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 18).take 4 = ["משאר", "מיני", "מתכות", "פסולים"] ∧
     (words.drop 40).take 5 = ["מקשה", "היא", "היא", "ולא", "חצוצרות"]) ∧
    ((trumpets296 false s).2 = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SilverAndScrapInTheTrumpets
