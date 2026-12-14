import VerifiedTalmud.Catalog
/-! 152a:12–13. Count the wife and the children. Rav Kahana, who gives it, is not identified among his namesakes. Ranks are numbers; all enter by one gate but lodge by rank. Rabbi Yitzḥak is not identified. -/
namespace Talmud.LodgingByRank
open Catalog

def paragraph12 : List String := ["רב", "כהנא", "הוה", "פסיק", "סידרא", "קמיה", "דרב", "כי", "מטא", "להאי", "קרא", "נגיד", "ואתנח", "אמר", "ש\"מ", "בטל", "ליה", "חמדיה", "דרב", "אמר", "רב", "כהנא", "מאי", "דכתיב", "(תהלים", "לג,", "ט)", "כי", "הוא", "אמר", "ויהי", "זו", "אשה", "הוא", "צוה", "ויעמוד", "אלו", "בנים", "תנא", "אשה", "חמת", "מלא", "צואה", "ופיה", "מלא", "דם", "והכל", "רצין", "אחריה"]
def paragraph13 : List String := ["(קהלת", "יב,", "ה)", "כי", "הולך", "האדם", "אל", "בית", "עולמו", "א\"ר", "יצחק", "מלמד", "שכל", "צדיק", "וצדיק", "נותנין", "לו", "מדור", "לפי", "כבודו", "משל", "למלך", "שנכנס", "הוא", "ועבדיו", "לעיר", "כשהן", "נכנסין", "כולן", "בשער", "אחד", "נכנסין", "כשהן", "לנין", "כל", "אחד", "ואחד", "נותנין", "לו", "מדור", "לפי", "כבודו"]

def words : List String := paragraph12 ++ paragraph13
abbrev sameLodging (a b : Nat) := decide (a = b)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 2 = ["קמיה", "דרב"]) else
  false

theorem textualCase (w c : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 30).take 8 = ["ויהי", "זו", "אשה", "הוא", "צוה", "ויעמוד", "אלו", "בנים"]) ∧
    (w = 1 → c = 1 → w + c = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 83).take 8 = ["כל", "אחד", "ואחד", "נותנין", "לו", "מדור", "לפי", "כבודו"]) ∧
    (sameLodging 1 1 = true ∧ sameLodging 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LodgingByRank
