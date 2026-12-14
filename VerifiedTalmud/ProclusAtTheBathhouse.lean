import VerifiedTalmud.Catalog
/-! 44b:7–9. The first flag marks that people urinate before the statue, the second that the idol is worshipped that way; Peor proves that such conduct need not annul an idol. The same flags; Peor is worshipped that way, but Aphrodite is not, so urinating before her shows contempt. Rabban Gamliel answering Proclus is taken as Rabban Gamliel of Yavneh. -/
namespace Talmud.ProclusAtTheBathhouse
open Catalog

def paragraph7 : List String := ["א\"ר", "חמא", "בר", "יוסף", "ברבי", "א\"ר", "אושעיא", "תשובה", "גנובה", "השיבו", "ר\"ג", "לאותו", "הגמון", "ואני", "אומר", "אינה", "גנובה"]
def paragraph8 : List String := ["מה", "גנובתיה", "דקאמר", "לו", "זו", "עומדת", "על", "פי", "הביב", "וכל", "אדם", "משתין", "בפניה", "וכי", "משתין", "בפניה", "מאי", "הוי", "והאמר", "רבא", "פעור", "יוכיח", "שמפערין", "לפניו", "בכל", "יום", "ואינו", "בטל"]
def paragraph9 : List String := ["ואני", "אומר", "אינה", "גנובה", "זו", "עבודתה", "בכך", "וזו", "אין", "עבודתה", "בכך"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev deceptive (urinatedBefore worshipByThat : Bool) := urinatedBefore && worshipByThat
abbrev showsContempt (urinatedBefore worshipByThat : Bool) := urinatedBefore && !worshipByThat

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hama-b-joseph» then decide ((words.drop 0).take 4 = ["א\"ר", "חמא", "בר", "יוסף"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 5).take 2 = ["א\"ר", "אושעיא"]) else
  if p = «rabban-gamliel» then decide ((words.drop 9).take 2 = ["השיבו", "ר\"ג"]) else
  if p = «rava» then decide ((words.drop 35).take 2 = ["והאמר", "רבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rebbi-hama-b-joseph» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 37).take 8 = ["פעור", "יוכיח", "שמפערין", "לפניו", "בכל", "יום", "ואינו", "בטל"]) ∧
    (deceptive true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rebbi-hama-b-joseph» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 49).take 7 = ["זו", "עבודתה", "בכך", "וזו", "אין", "עבודתה", "בכך"]) ∧
    (showsContempt true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ProclusAtTheBathhouse
