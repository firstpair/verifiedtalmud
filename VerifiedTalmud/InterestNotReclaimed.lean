import VerifiedTalmud.Catalog
/-! 61b:17. The verse hands the lender over to death and not to repayment. Rabbi Yitzḥak, who gives this reason, is left unnamed. The second verse leaves the matter to fear of Heaven and not to repayment. Rav Adda bar Ahava, who cites it, is left unnamed because the catalog has two sages of that name. -/
namespace Talmud.InterestNotReclaimed
open Catalog

def words : List String := ["א\"ר", "יצחק", "מ\"ט", "דרבי", "יוחנן", "דאמר", "קרא", "(יחזקאל", "יח,", "יג)", "בנשך", "נתן", "ותרבית", "לקח", "וחי", "לא", "יחיה", "את", "כל", "התועבות", "האלה", "עשה", "למיתה", "ניתן", "ולא", "להשבון", "רב", "אדא", "בר", "אהבה", "אמר", "אמר", "קרא", "(ויקרא", "כה,", "לו)", "אל", "תקח", "מאתו", "נשך", "ותרבית", "ויראת", "מאלהיך", "למורא", "ניתן", "ולא", "להשבון"]

abbrev courtReclaims (fixedInterest yohananView : Bool) := fixedInterest && !yohananView
abbrev repaid (givenOverToDeath leftToFear : Bool) := !(givenOverToDeath || leftToFear)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 4 = ["דרבי", "יוחנן", "דאמר", "קרא"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 4 = ["למיתה", "ניתן", "ולא", "להשבון"]) ∧
    (courtReclaims true y = true ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (d f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 43).take 4 = ["למורא", "ניתן", "ולא", "להשבון"]) ∧
    (repaid d f = true ↔ d = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases f <;> decide

end Talmud.InterestNotReclaimed
