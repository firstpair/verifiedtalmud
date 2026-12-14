import VerifiedTalmud.Catalog
/-! 64b:18–19. The teaching of Rabbi Yaakov. He is not linked because the catalog does not settle which Rabbi Yaakov is meant. Abaye builds the a fortiori argument on this case, where the payment follows a false oath. -/
namespace Talmud.DoubleWithoutAnOath
open Catalog

def paragraph18 : List String := ["לא", "ס\"ד", "דתניא", "רבי", "יעקב", "אומר", "שנים", "ישלם", "שלא", "בשבועה", "אתה", "אומר", "שלא", "בשבועה", "או", "אינו", "אלא", "בשבועה", "אמרת", "לא", "כך", "היה"]
def paragraph19 : List String := ["מאי", "לא", "כך", "היה", "אמר", "אביי", "לא", "לכתוב", "רחמנא", "שנים", "ישלם", "בגנב", "וליתי", "בק\"ו", "מטוען", "טענת", "גנב", "ומה", "טוען", "טענת", "גנב", "דבהיתירא", "אתא", "לידיה", "אמר", "קרא", "לישלם", "תרי", "גנב", "עצמו", "דבאיסורא", "אתא", "לידיה", "לא", "כל", "שכן"]

def words : List String := paragraph18 ++ paragraph19
abbrev double (thief swore : Bool) := thief || swore

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 26).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 4 = ["שנים", "ישלם", "שלא", "בשבועה"]) ∧
    (double true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 39).take 11 = ["ומה", "טוען", "טענת", "גנב", "דבהיתירא", "אתא", "לידיה", "אמר", "קרא", "לישלם", "תרי"]) ∧
    (double false o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.DoubleWithoutAnOath
