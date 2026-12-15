import VerifiedTalmud.Catalog
/-! 105a:14–15. Represent the editorial argument by linking a repeated topic to the next clause it introduces. The intermediate topic is itself repeated. Following both links reaches tearing in anger or mourning. -/
namespace Talmud.WhyTheTwoStitchesAreRepeated
open Catalog

def paragraph14 : List String := ["והתופר", "ב'", "תפירות:", "הא", "תנינא", "באבות", "מלאכות", "והתופר", "ב'", "תפירות", "משום", "דקבעי", "למיתנא", "סיפא", "והקורע", "ע\"מ", "לתפור", "ב'", "תפירות", "קתני", "נמי", "התופר", "והקורע", "הא", "נמי", "תנינא", "באבות", "מלאכות", "אלא", "משום", "דקבעי", "למיתני", "סיפא", "הקורע", "בחמתו", "ועל", "מתו", "משום", "הכי", "קתני", "[התופר", "שתי", "תפירות]:"]
def paragraph15 : List String := ["והקורע", "ע\"מ", "לתפור", "שתי", "תפירות:", "היכי", "משכחת", "לה"]

def words : List String := paragraph14 ++ paragraph15
inductive Topic where | sewing | tearingToSew | angerOrLoss deriving DecidableEq
open Topic
abbrev leadsTo : Topic → Option Topic | sewing => some tearingToSew | tearingToSew => some angerOrLoss | angerOrLoss => none

theorem textualCase  :
    ((words.drop 3).take 4 = ["הא", "תנינא", "באבות", "מלאכות"] ∧
     (words.drop 10).take 9 = ["משום", "דקבעי", "למיתנא", "סיפא", "והקורע", "ע\"מ", "לתפור", "ב'", "תפירות"]) ∧
    (leadsTo sewing = some tearingToSew ∧ leadsTo sewing ≠ some angerOrLoss) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 6 = ["והקורע", "הא", "נמי", "תנינא", "באבות", "מלאכות"] ∧
     (words.drop 33).take 4 = ["הקורע", "בחמתו", "ועל", "מתו"] ∧
     (words.drop 43).take 5 = ["והקורע", "ע\"מ", "לתפור", "שתי", "תפירות:"]) ∧
    ((leadsTo sewing).bind leadsTo = some angerOrLoss ∧ (leadsTo tearingToSew).bind leadsTo = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyTheTwoStitchesAreRepeated
