import VerifiedTalmud.Catalog
/-! 40a:10–12. The baraita taught before Rav Sheshet reads “this is the law of one who gives birth” as one offering for many offspring. The mishna’s Rabbi Shimon is taken as Rabbi Shimon bar Yoḥai, the usual referent of plain Rabbi Shimon in a mishna. The revised baraita says no: a second birth after her days of purity are complete needs its own offering, so two are brought whatever the number of offspring. -/
namespace Talmud.OneOfferingForManyOffspring
open Catalog

def paragraph10 : List String := ["ורבי", "שמעון", "נפקא", "ליה", "מדתני", "תנא", "קמיה", "דרב", "ששת", "(ויקרא", "יב,", "ז)", "זאת", "תורת", "היולדת", "מלמד", "שמביאה", "קרבן", "אחד", "על", "ולדות", "הרבה", "יכול", "תביא", "על", "לידה", "ועל", "זיבה", "כאחת"]
def paragraph11 : List String := ["אלא", "יולדת", "דאכלה", "דם", "ויולדת", "דאכלה", "חלב", "בחד", "קרבן", "תסגי", "לה"]
def paragraph12 : List String := ["אלא", "יכול", "תביא", "על", "לידה", "שלפני", "מלאת", "ועל", "לידה", "שלאחר", "מלאת", "כאחת", "ת\"ל", "זאת", "ורבנן", "אע\"ג", "דכתיב", "זאת", "איצטריך", "לבן", "או", "לבת"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev offerings (offspring : Nat) (secondAfterTerm : Bool) : Nat := if secondAfterTerm then 2 else min offspring 1

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["ורבי", "שמעון", "נפקא"]) else
  if p = «rav-sheshet» then decide ((words.drop 6).take 3 = ["קמיה", "דרב", "ששת"]) else
  false

theorem textualCase (n : Nat) (h : 0 < n) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 15).take 7 = ["מלמד", "שמביאה", "קרבן", "אחד", "על", "ולדות", "הרבה"]) ∧
    (offerings n false = 1) := by
  refine ⟨by decide, ?_⟩
  show min n 1 = 1
  omega

theorem consequence (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 47).take 5 = ["ועל", "לידה", "שלאחר", "מלאת", "כאחת"]) ∧
    (offerings n true = 2) := by
  refine ⟨by decide, ?_⟩
  simp [offerings]

end Talmud.OneOfferingForManyOffspring
