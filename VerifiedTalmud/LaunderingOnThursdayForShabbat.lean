import VerifiedTalmud.Catalog
/-! 29b:4. The first flag marks laundering on Thursday, the second wearing the garment before Shabbat. Laundering serves the honor of Shabbat only if the garment is kept for it. The flags are as before. Wearing the garment at once leaves no honor for Shabbat. Rav Hamnuna is not named, since the catalog has two entries for him and nothing here chooses. -/
namespace Talmud.LaunderingOnThursdayForShabbat
open Catalog

def words : List String := ["מתיב", "רב", "המנונא", "בחמישי", "מותרים", "מפני", "כבוד", "השבת", "למאי", "אילימא", "לכבס", "וללבוש", "מאי", "כבוד", "שבת", "איכא"]

abbrev honorsShabbat (launderThursday wearBeforeShabbat : Bool) := launderThursday && !wearBeforeShabbat

theorem textualCase (w : Bool) :
    ((words.drop 3).take 5 = ["בחמישי", "מותרים", "מפני", "כבוד", "השבת"]) ∧
    (honorsShabbat true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (l : Bool) :
    ((words.drop 9).take 7 = ["אילימא", "לכבס", "וללבוש", "מאי", "כבוד", "שבת", "איכא"]) ∧
    (honorsShabbat l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LaunderingOnThursdayForShabbat
