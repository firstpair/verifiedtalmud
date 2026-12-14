import VerifiedTalmud.Catalog
/-! 59a:14–18. The flags mark blood from the inner altar, Rabbi Yishmael’s view and Rabbi Shimon ben Yoḥai’s view. The remainder from the inner altar goes on the western base, that of the outer altar on the southern base. Rabbi Yishmael: both on the western base. Rabbi Shimon ben Yoḥai: both on the southern base, because, Rav Ashi explains, he holds the entrance is in the south; the school of Rabbi Yishmael taught as he did. -/
namespace Talmud.WhichBaseForTheRemainingBlood
open Catalog

def paragraph14 : List String := ["ושל", "מזבח", "החיצון", "היה", "שופך", "על", "יסוד", "דרומית", "ת\"ר", "(ויקרא", "ד,", "ל)", "יסוד", "המזבח", "זה", "יסוד", "דרומית", "אתה", "אומר", "יסוד", "דרומית", "או", "אינו", "אלא", "יסוד", "מערבית"]
def paragraph15 : List String := ["אמרת", "ילמד", "ירידתו", "מן", "הכבש", "ליציאתו", "מן", "ההיכל", "מה", "יציאתו", "מן", "ההיכל", "בסמוך", "לו", "ואי", "זה", "זה", "יסוד", "מערבי", "אף", "ירידתו", "מן", "הכבש", "בסמוך", "לו", "ואי", "זה", "זה", "יסוד", "דרומי"]
def paragraph16 : List String := ["תניא", "ר'", "ישמעאל", "אומר", "זה", "וזה", "יסוד", "מערבי", "ר'", "שמעון", "בן", "יוחאי", "אומר", "זה", "וזה", "יסוד", "דרומי", "בשלמא", "ר'", "ישמעאל", "קסבר", "ילמד", "סתום", "ממפורש"]
def paragraph17 : List String := ["אלא", "ר'", "שמעון", "בן", "יוחאי", "מאי", "טעמא", "אמר", "רב", "אשי", "קסבר", "פתחא", "בדרום", "קאי"]
def paragraph18 : List String := ["תנא", "דבי", "רבי", "ישמעאל", "בדבי", "רבי", "שמעון", "בן", "יוחאי", "זה", "וזה", "יסוד", "דרומית", "וסימניך", "משכוה", "גברי", "לגברא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
abbrev westernBase (innerAltar followsYishmael followsShimon : Bool) := followsYishmael || (innerAltar && !followsShimon)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 65).take 3 = ["שמעון", "בן", "יוחאי"]) else
  if p = «rav-ashi» then decide ((words.drop 87).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 96).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 8 = ["ושל", "מזבח", "החיצון", "היה", "שופך", "על", "יסוד", "דרומית"]) ∧
    (westernBase true false s = !s ∧ westernBase false false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 60).take 4 = ["זה", "וזה", "יסוד", "מערבי"]) ∧
    (westernBase i true s = true ∧ westernBase i false true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

end Talmud.WhichBaseForTheRemainingBlood
