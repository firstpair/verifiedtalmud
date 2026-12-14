import VerifiedTalmud.Catalog
/-! 97b:5–8. The flags mark divorce and that it is uncertain. Rabbi Zeira says wherever she is divorced and not divorced, the husband must feed her. Rabbi Shimon in the mishna is taken as Rabbi Shimon bar Yoḥai. The flags are as before. The clause includes a woman whose divorce is uncertain, not a certain divorcée, who is not fed. -/
namespace Talmud.UncertainlyDivorcedWife
open Catalog

def paragraph5 : List String := ["אי", "רבי", "שמעון", "הא", "תנא", "ליה", "רישא", "מן", "האירוסין", "לא", "תמכור", "כו'"]
def paragraph6 : List String := ["מהו", "דתימא", "אלמנה", "מן", "האירוסין", "הוא", "דלא", "נפיש", "חן", "דידה", "אבל", "גרושה", "דנפיש", "חן", "דידה", "אימא", "תיבעי", "חן"]
def paragraph7 : List String := ["הא", "נמי", "תנינא", "כל", "שאין", "לה", "מזונות", "לאתויי", "מאי", "לאו", "לאתויי", "גרושה"]
def paragraph8 : List String := ["לא", "לאתויי", "מגורשת", "ואינה", "מגורשת", "כדרבי", "זירא", "דאמר", "ר'", "זירא", "כל", "מקום", "שאמרו", "מגורשת", "ואינה", "מגורשת", "בעל", "חייב", "במזונותי'"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev husbandFeeds (divorced uncertain : Bool) : Bool := !divorced || uncertain

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 4 = ["אי", "רבי", "שמעון", "הא"]) else
  if p = «rav-zera» then decide ((words.drop 49).take 4 = ["דאמר", "ר'", "זירא", "כל"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 52).take 8 = ["כל", "מקום", "שאמרו", "מגורשת", "ואינה", "מגורשת", "בעל", "חייב"]) ∧
    (husbandFeeds true true = true ∧ husbandFeeds true false = false ∧ husbandFeeds false u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 42).take 5 = ["לא", "לאתויי", "מגורשת", "ואינה", "מגורשת"]) ∧
    (husbandFeeds true false = false ∧ husbandFeeds false u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.UncertainlyDivorcedWife
