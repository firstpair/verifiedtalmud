import VerifiedTalmud.Catalog
/-! 26a:16–17. The flags mark Friday and Thursday under Rabbi Yehuda. On Friday, out of honor for Shabbat, they do not purify. Same flags. On Thursday the priests are busy removing the ashes. -/
namespace Talmud.NoPurificationOnFridayOrThursday
open Catalog

def paragraph16 : List String := ["מתני׳", "משעבר", "הרגל", "מעבירין", "על", "טהרת", "עזרה", "עבר", "הרגל", "ליום", "ששי", "לא", "היו", "מעבירין", "מפני", "כבוד", "השבת", "רבי", "יהודה", "אומר", "אף", "לא", "ביום", "ה'", "שאין", "הכהנים", "פנויין:"]
def paragraph17 : List String := ["גמ׳", "תנא", "שאין", "הכהנים", "פנויין", "מלהוציא", "בדשן:"]

def words : List String := paragraph16 ++ paragraph17
abbrev purifyAllowed (friday thursdayByYehuda : Bool) : Bool := !friday && !thursdayByYehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 10 = ["עבר", "הרגל", "ליום", "ששי", "לא", "היו", "מעבירין", "מפני", "כבוד", "השבת"]) ∧
    (purifyAllowed true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 5 = ["שאין", "הכהנים", "פנויין", "מלהוציא", "בדשן:"]) ∧
    (purifyAllowed f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.NoPurificationOnFridayOrThursday
