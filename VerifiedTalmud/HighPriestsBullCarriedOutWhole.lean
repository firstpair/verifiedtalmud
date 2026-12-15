import VerifiedTalmud.Catalog
/-! 50a:15–17. First flag: it is being carried out of the camp; second: it is being burned. It is carried out whole, but burned cut into pieces like a burnt offering. First flag: the animal is a burnt offering; second: it is the High Priest’s bull. Just as its dung stays inside, its flesh stays in its skin. -/
namespace Talmud.HighPriestsBullCarriedOutWhole
open Catalog

def paragraph15 : List String := ["אלא", "אמר", "רבא", "תניא", "(ויקרא", "ד,", "יא)", "וקרבו", "ופרשו", "והוציא", "מלמד", "שמוציאו", "שלם"]
def paragraph16 : List String := ["יכול", "ישרפנו", "שלם", "נאמר", "כאן", "(ויקרא", "ד,", "יא)", "ראשו", "וכרעיו", "ונאמר", "להלן", "(ויקרא", "א,", "יב)", "ראשו", "וכרעיו", "מה", "להלן", "ע\"י", "ניתוח", "אף", "כאן", "על", "ידי", "ניתוח"]
def paragraph17 : List String := ["אי", "מה", "להלן", "בהפשט", "אף", "כאן", "נמי", "בהפשט", "תלמוד", "לומר", "וקרבו", "ופרשו", "מאי", "תלמודא", "א\"ר", "פפא", "כשם", "שפרשו", "בקרבו", "כך", "בשרו", "בעורו"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev whole (carrying burning : Bool) : Bool := carrying && !burning
abbrev flayed (burntOffering bullOfPriest : Bool) : Bool := burntOffering && !bullOfPriest

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 54).take 1 = ["פפא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 10).take 3 = ["מלמד", "שמוציאו", "שלם"]) ∧
    (whole true false = true ∧ whole c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 55).take 6 = ["כשם", "שפרשו", "בקרבו", "כך", "בשרו", "בעורו"]) ∧
    (flayed true false = true ∧ flayed b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.HighPriestsBullCarriedOutWhole
