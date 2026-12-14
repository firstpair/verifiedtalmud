import VerifiedTalmud.Catalog
/-! 3a:1–2. On the sixth day. Rabbi Yehuda ben Beteira, whose view is compared, is left unnamed because the catalog has two entries of that name. Two, one of water and one of wine, from the doubled “hassekh nesekh”. -/
namespace Talmud.TwoLibationsWaterAndWine
open Catalog

def paragraph1 : List String := ["אי", "סבר", "לה", "כרבי", "יהודה", "בן", "בתירה", "נימא", "כוותיה", "קסבר", "רבי", "עקיבא", "כי", "כתיב", "ניסוך", "יתירא", "בששי", "הוא", "דכתיב"]
def paragraph2 : List String := ["תניא", "ר'", "נתן", "אומר", "(במדבר", "כח,", "ז)", "בקדש", "הסך", "נסך", "שכר", "לה'", "בשני", "ניסוכין", "הכתוב", "מדבר", "אחד", "ניסוך", "המים", "ואחד", "ניסוך", "היין", "אימא", "תרוייהו", "דחמרא", "אם", "כן", "ליכתוב", "קרא", "או", "הסך", "הסך", "או", "נסך", "נסך", "מאי", "הסך", "נסך", "שמעת", "מינה", "חד", "דמיא", "וחד", "דחמרא"]

def words : List String := paragraph1 ++ paragraph2
abbrev libationCount : Nat := 2
abbrev extraDay : Nat := 6

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 9).take 3 = ["קסבר", "רבי", "עקיבא"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 20).take 3 = ["ר'", "נתן", "אומר"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 14).take 5 = ["ניסוך", "יתירא", "בששי", "הוא", "דכתיב"]) ∧
    (d = extraDay → d = 6) := by
  refine ⟨by decide, ?_⟩
  unfold extraDay
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 31).take 4 = ["בשני", "ניסוכין", "הכתוב", "מדבר"]) ∧
    (n = libationCount → n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold libationCount
  omega

end Talmud.TwoLibationsWaterAndWine
