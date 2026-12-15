import VerifiedTalmud.Catalog
/-! 74b:12–14. The flags mark that each party is barred from the congregation. An Ammonite or Moabite convert, being barred, may marry a mamzeret; Rabbi Yehuda (bar Il’ai) forbids a convert a mamzeret only when the convert may enter the congregation. From nine years and one day. Rabbi Yosei (the Tanna) narrows the list to those whose offspring are unfit; Rabban Shimon ben Gamliel’s view continues beyond the section and is taken as Rabban Shimon ben Gamliel II. -/
namespace Talmud.AmmoniteConvertsAndTheMamzeret
open Catalog

def paragraph12 : List String := ["אלא", "אמר", "רבא", "גר", "עמוני", "ומואבי", "איכא", "בינייהו", "והכי", "קאמר", "כל", "האסורים", "לבא", "בקהל", "ומאי", "ניהו", "גר", "עמוני", "ומואבי", "מותרין", "לבא", "זה", "בזה"]
def paragraph13 : List String := ["אי", "הכי", "מאי", "ר'", "יהודה", "אוסר", "ה\"ק", "אע\"פ", "שרבי", "יהודה", "אוסר", "גר", "בממזרת", "הני", "מילי", "גר", "דראוי", "לבא", "בקהל", "אבל", "גר", "עמוני", "ומואבי", "דאין", "ראויין", "לבא", "בקהל", "לא"]
def paragraph14 : List String := ["תנו", "רבנן", "בן", "תשע", "שנים", "ויום", "אחד", "גר", "עמוני", "ומואבי", "מצרי", "ואדומי", "כותי", "ונתין", "חלל", "וממזר", "שבאו", "על", "הכהנת", "ועל", "הלויה", "ועל", "בת", "ישראל", "[פסלוה]", "ר'", "יוסי", "אומר", "כל", "שזרעו", "פסול", "פוסל", "וכל", "שאין", "זרעו", "פסול", "אינו", "פוסל", "רבן", "שמעון", "בן", "גמליאל", "אומר"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev mayMarryEachOther (aBarred bBarred : Bool) : Bool := aBarred == bBarred
abbrev disqualifies (years days : Nat) : Prop := years > 9 ∨ (years = 9 ∧ days ≥ 1)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 76).take 2 = ["ר'", "יוסי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 89).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 16).take 7 = ["גר", "עמוני", "ומואבי", "מותרין", "לבא", "זה", "בזה"]) ∧
    (mayMarryEachOther true true = true ∧ mayMarryEachOther true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y d : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 53).take 5 = ["בן", "תשע", "שנים", "ויום", "אחד"]) ∧
    (disqualifies 9 1 ∧ ¬ disqualifies 9 0 ∧ disqualifies (9 + y + 1) d) := by
  refine ⟨by decide, ?_⟩
  unfold disqualifies
  omega

end Talmud.AmmoniteConvertsAndTheMamzeret
