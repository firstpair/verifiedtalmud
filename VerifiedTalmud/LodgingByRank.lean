import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 152a:12–13. Count the wife and the children. Ranks are numbers; all enter by one gate but lodge by rank. -/
namespace Talmud.LodgingByRank
open Catalog

def paragraph12 : List String := ["רב", "כהנא", "הוה", "פסיק", "סידרא", "קמיה", "דרב", "כי", "מטא", "להאי", "קרא", "נגיד", "ואתנח", "אמר", "ש\"מ", "בטל", "ליה", "חמדיה", "דרב", "אמר", "רב", "כהנא", "מאי", "דכתיב", "(תהלים", "לג,", "ט)", "כי", "הוא", "אמר", "ויהי", "זו", "אשה", "הוא", "צוה", "ויעמוד", "אלו", "בנים", "תנא", "אשה", "חמת", "מלא", "צואה", "ופיה", "מלא", "דם", "והכל", "רצין", "אחריה"]
def paragraph13 : List String := ["(קהלת", "יב,", "ה)", "כי", "הולך", "האדם", "אל", "בית", "עולמו", "א\"ר", "יצחק", "מלמד", "שכל", "צדיק", "וצדיק", "נותנין", "לו", "מדור", "לפי", "כבודו", "משל", "למלך", "שנכנס", "הוא", "ועבדיו", "לעיר", "כשהן", "נכנסין", "כולן", "בשער", "אחד", "נכנסין", "כשהן", "לנין", "כל", "אחד", "ואחד", "נותנין", "לו", "מדור", "לפי", "כבודו"]

def words : List String := paragraph12 ++ paragraph13
abbrev sameLodging (a b : Nat) := decide (a = b)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 2 = ["קמיה", "דרב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph12.drop 19).take 3 = ["אמר", "רב", "כהנא"]) else
  if p = «rabbi-yitzhak» then decide ((paragraph13.drop 10).take 1 = ["יצחק"]) else
  false

theorem textualCase (w c : Nat) :
    (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    ((inPassage «rav» = true ∧
     (words.drop 30).take 8 = ["ויהי", "זו", "אשה", "הוא", "צוה", "ויעמוד", "אלו", "בנים"]) ∧
    (w = 1 → c = 1 → w + c = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    ((inPassage «rav» = true ∧
     (words.drop 83).take 8 = ["כל", "אחד", "ואחד", "נותנין", "לו", "מדור", "לפי", "כבודו"]) ∧
    (sameLodging 1 1 = true ∧ sameLodging 1 2 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LodgingByRank
