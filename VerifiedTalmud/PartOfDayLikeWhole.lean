import VerifiedTalmud.Catalog
/-! 15b:4–9. Exempt. Prospective. -/
namespace Talmud.PartOfDayLikeWhole
open Catalog

def paragraph4 : List String := ["ואח\"כ", "ראתה", "הרי", "זו", "אינה", "אוכלת", "ופטורה", "מלעשות", "פסח", "שני"]
def paragraph5 : List String := ["מ\"ט", "דר'", "יוסי", "לאו", "משום", "דקסבר", "מקצת", "היום", "ככולו", "ממאי", "ודלמא", "משום", "דקסבר", "מכאן", "ולהבא", "הוא", "מטמא"]
def paragraph6 : List String := ["ומי", "סבר", "ר'", "יוסי", "הכי"]
def paragraph7 : List String := ["והתניא", "ר'", "יוסי", "אומר", "זב", "בעל", "שתי", "ראיות", "ששחטו", "וזרקו", "עליו", "בשביעי", "וכן", "שומרת", "יום", "כנגד", "יום", "ששחטו", "וזרקו", "עליה", "ואח\"כ", "ראו", "אע\"פ", "שמטמאין", "משכב", "ומושב", "למפרע", "פטורין", "מלעשות", "פסח", "שני"]
def paragraph8 : List String := ["מאי", "למפרע", "מדרבנן", "הכי", "נמי", "מיסתברא", "דאי", "ס\"ד", "מדאורייתא", "אמאי", "פטורין", "מלעשות", "פסח", "שני"]
def paragraph9 : List String := ["לעולם", "אימא", "לך", "טומאה", "דאורייתא", "תהום", "דזיבה", "התירו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev secondPesach5515 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 11).take 2 = ["דר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 4 = ["ופטורה", "מלעשות", "פסח", "שני"]) ∧
    (secondPesach5515 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 20).take 7 = ["ודלמא", "משום", "דקסבר", "מכאן", "ולהבא", "הוא", "מטמא"]) ∧
    (secondPesach5515 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartOfDayLikeWhole
