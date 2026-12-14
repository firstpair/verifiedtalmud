import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 63b:14–15. View 1 is his: idolatrous priests trained the calves to run to the wealthy, who were then told to sacrifice themselves. View 2 is Rava’s. Under view 2 the one sacrificed is the worshipper’s son, and the priest tells the father to come and kiss the idol. -/
namespace Talmud.CalvesThatKissTheSacrifice
open Catalog

def paragraph14 : List String := ["מאי", "(הושע", "יג,", "ב)", "זובחי", "אדם", "עגלים", "ישקון", "א\"ר", "יצחק", "דבי", "רבי", "אמי", "שהיו", "משרתי", "עבודת", "כוכבים", "נותנים", "עיניהם", "בבעלי", "ממון", "ומרעיבים", "את", "העגלים", "ועושין", "דמות", "עצבים", "ומעמידין", "בצד", "אבוסיהן", "ומוציאין", "אותן", "לחוץ", "כיון", "שראו", "אותן", "רצין", "אחריהן", "וממשמשין", "בהן", "אומרים", "לו", "עבודת", "כוכבים", "חפץ", "בך", "יבא", "ויזבח", "עצמו", "לו"]
def paragraph15 : List String := ["אמר", "רבא", "האי", "זובחי", "אדם", "עגלים", "ישקון", "עגלים", "ישקון", "לזבוח", "אדם", "מיבעי", "ליה", "אלא", "אמר", "רבא", "כל", "הזובח", "את", "בנו", "לעבודת", "כוכבים", "אמר", "לו", "דורון", "גדול", "הקריב", "לו", "יבא", "וישק", "לו"]

def words : List String := paragraph14 ++ paragraph15
abbrev sacrificedMan (view : Nat) (wealthyMan ownSon : Bool) := if view = 1 then wealthyMan else ownSon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-of-the-school-of-rabbi-ami» then decide ((words.drop 9).take 4 = ["יצחק", "דבי", "רבי", "אמי"]) else
  if p = «rava» then decide ((words.drop 51).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak-of-the-school-of-rabbi-ami» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 8 = ["שהיו", "משרתי", "עבודת", "כוכבים", "נותנים", "עיניהם", "בבעלי", "ממון"]) ∧
    (sacrificedMan 1 true false = true ∧ sacrificedMan 1 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yitzhak-of-the-school-of-rabbi-ami» = true ∧
     inPassage «rava» = true ∧
     (words.drop 66).take 6 = ["כל", "הזובח", "את", "בנו", "לעבודת", "כוכבים"]) ∧
    (sacrificedMan 2 w true = true ∧ sacrificedMan 2 w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.CalvesThatKissTheSacrifice
