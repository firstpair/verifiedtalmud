import VerifiedTalmud.Catalog
/-! 22a:11–13. Rabbi Shimon reads “he and his children with him” and “his wife shall go out with him” as an obligation to feed them. The flags mark a child and a wife. Children cannot work to eat, a wife can; a wife will not go begging, children will. Each verse closes a gap the other leaves open. The flags mark a child fit to work and a wife who goes begging, neither of which holds. -/
namespace Talmud.MasterFeedsTheSlavesWifeAndChildren
open Catalog

def paragraph11 : List String := ["ת\"ר", "(ויקרא", "כה,", "מא)", "ויצא", "מעמך", "הוא", "ובניו", "עמו", "א\"ר", "שמעון", "אם", "הוא", "נמכר", "בניו", "ובנותיו", "מי", "נמכרים", "מכאן", "שרבו", "חייב", "במזונות", "בניו", "כיוצא", "בדבר", "אתה", "אומר", "אם", "בעל", "אשה", "הוא", "ויצאה", "אשתו", "עמו", "א\"ר", "שמעון", "אם", "הוא", "נמכר", "אשתו", "מי", "נמכרה", "מכאן", "שרבו", "חייב", "במזונות", "אשתו"]
def paragraph12 : List String := ["וצריכא", "דאי", "אשמועינן", "בניו", "משום", "דלא", "בני", "מיעבד", "ומיכל", "נינהו", "אבל", "אשתו", "דבת", "מיכל", "ומיעבד", "היא", "אימא", "תעביד", "ותיכול"]
def paragraph13 : List String := ["ואי", "אשמעינן", "אשתו", "דלאו", "דירכה", "להדורי", "אבל", "בניו", "דדירכייהו", "להדורי", "אימא", "לא", "צריכא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev masterFeeds (isChild isWife : Bool) := isChild || isWife
abbrev bothNeeded (childFitToWork wifeGoesAround : Bool) := !childFitToWork || !wifeGoesAround

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 1 = ["שמעון"]) else
  false

theorem textualCase (c w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 5 = ["מכאן", "שרבו", "חייב", "במזונות", "בניו"]) ∧
    (masterFeeds true w = true ∧ masterFeeds c true = true ∧ masterFeeds false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

theorem consequence (c w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 57).take 6 = ["אבל", "אשתו", "דבת", "מיכל", "ומיעבד", "היא"]) ∧
    (bothNeeded false w = true ∧ bothNeeded c false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

end Talmud.MasterFeedsTheSlavesWifeAndChildren
