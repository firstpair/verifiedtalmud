import VerifiedTalmud.Catalog
/-! 4a:15–16. Rabbi Abba bar Kahana reads halila as “profane”. The first flag marks a wicked man, the second a completely righteous one, who is not swept away. The righteous cut off are those not completely righteous. -/
namespace Talmud.RighteousAndWickedTogether
open Catalog

def paragraph15 : List String := ["א\"ר", "אבא", "בר", "כהנא", "מאי", "דכתיב", "(בראשית", "יח,", "כה)", "חלילה", "לך", "מעשות", "כדבר", "הזה", "להמית", "צדיק", "עם", "רשע", "אמר", "אברהם", "לפני", "הקב\"ה", "רבש\"ע", "חולין", "הוא", "מעשות", "כדבר", "הזה", "להמית", "צדיק", "עם", "רשע"]
def paragraph16 : List String := ["ולא", "והכתיב", "(יחזקאל", "כא,", "ח)", "והכרתי", "ממך", "צדיק", "ורשע", "בצדיק", "שאינו", "גמור"]

def words : List String := paragraph15 ++ paragraph16
abbrev sweptAway (wicked completelyRighteous : Bool) := wicked || !completelyRighteous

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 1).take 3 = ["אבא", "בר", "כהנא"]) else
  if p = «abraham» then decide ((words.drop 19).take 1 = ["אברהם"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 23).take 5 = ["חולין", "הוא", "מעשות", "כדבר", "הזה"]) ∧
    (sweptAway w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 41).take 3 = ["בצדיק", "שאינו", "גמור"]) ∧
    (sweptAway w false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RighteousAndWickedTogether
