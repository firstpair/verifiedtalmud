import VerifiedTalmud.Catalog
/-! 17a:15–17. The first number counts the terms, the second the sela each contributes. Rabbi Meir derives from the three terms that the severance gift is worth fifteen sela. Sages are numbered 2 for Rabbi Shimon and 3 for Rabbi Eliezer ben Ya’akov. Mules grow in value though they do not reproduce, so they are like the blessing of flock and harvest; money does not, though Rabbi Eliezer ben Ya’akov includes it because one trades with it. Rabbi Shimon is taken to be Rabbi Shimon bar Yoḥai; Rabbi Eliezer ben Ya’akov is left unnamed because the catalog cannot tell his two entries apart. -/
namespace Talmud.SeveranceGiftFromFlockFloorAndPress
open Catalog

def paragraph15 : List String := ["בשלמא", "לר'", "מאיר", "היינו", "דכתיב", "צאן", "גורן", "ויקב", "אלא", "לר'", "יהודה", "ורבי", "שמעון", "האי", "צאן", "גורן", "ויקב", "למה", "לי"]
def paragraph16 : List String := ["האי", "מיבעי", "ליה", "לכדתניא", "יכול", "לא", "יהו", "מעניקין", "אלא", "מצאן", "גורן", "ויקב", "מנין", "לרבות", "כל", "דבר", "ת\"ל", "אשר", "ברכך", "יי'", "אלהיך", "א\"כ", "מה", "ת\"ל", "צאן", "גורן", "ויקב", "לומר", "לך", "מה", "צאן", "גורן", "ויקב", "מיוחדים", "שישנן", "בכלל", "ברכה", "אף", "כל", "שישנן", "בכלל", "ברכה", "יצאו", "כספים", "דברי", "ר'", "שמעון", "רבי", "אליעזר", "בן", "יעקב", "אומר", "יצאו", "פרדות"]
def paragraph17 : List String := ["ור'", "שמעון", "פרדות", "משבחן", "בגופייהו", "ורבי", "אליעזר", "בן", "יעקב", "כספים", "עביד", "בהו", "עיסקא"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev minimum (terms selaEach : Nat) : Nat := terms * selaEach
abbrev excluded (sage : Nat) (item : String) : Bool := sage = 2 ∧ item = "money"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["לר'", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 2 = ["לר'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 73).take 3 = ["ור'", "שמעון", "פרדות"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 8 = ["בשלמא", "לר'", "מאיר", "היינו", "דכתיב", "צאן", "גורן", "ויקב"]) ∧
    (minimum 3 5 = 15 ∧ minimum 3 s = 3 * s) := by
  refine ⟨by decide, ?_⟩
  unfold minimum
  omega

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 73).take 5 = ["ור'", "שמעון", "פרדות", "משבחן", "בגופייהו"]) ∧
    (excluded 2 "money" = true ∧ excluded 2 "mules" = false ∧ excluded 3 "money" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeveranceGiftFromFlockFloorAndPress
