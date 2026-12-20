import VerifiedTalmud.Catalog
/-! 6b:23, 6b:24. Take four nested levels of maternal resemblance. Contrast applying the head-and-majority threshold used for firstborn status with requiring one sign. The weak but nonzero case alone distinguishes the readings. Both hypotheses use the same strong predicate for firstborn status. They agree on a wholly dissimilar camel and on sufficient resemblance, but the next side asks about a departure from ordinary camel appearance. -/
namespace Talmud.HeadMajorityAndOneSign
open Catalog

def paragraph23 : List String := ["איבעיא", "להו", "לאכילה", "מי", "בעי", "ר\"ש", "ראשו", "ורובו", "או", "לא"]
def paragraph24 : List String := ["לענין", "בכורה", "כתיב", "(במדבר", "יח,", "יז)", "אך", "בכור", "שור", "עד", "שיהא", "הוא", "שור", "ובכורו", "שור", "אבל", "לאכילה", "גמל", "הוא", "דאמר", "רחמנא", "דאסיר", "הא"]
def context6bp22 : List String := ["ת\"ר", "רחל", "שילדה", "מין", "עז", "ועז", "שילדה", "מין", "רחל", "פטורה", "מן", "הבכורה", "ואם", "יש", "בו", "מקצת", "סימנים", "חייבת", "ר'", "שמעון", "אומר", "עד", "שיהא", "ראשו", "ורובו", "דומה", "לאמו"]
def context7ap1 : List String := ["אישתני", "מגמל", "שפיר", "דמי", "או", "דלמא", "לא", "שנא"]
def words : List String := paragraph23 ++ paragraph24

inductive Degree where
  | none | single | majorityWithHead | entire
  deriving DecidableEq
def strong (d : Degree) := decide (d = .majorityWithHead ∨ d = .entire)
def oneSign (d : Degree) := decide (d ≠ .none)
def eating (sameThreshold : Bool) (d : Degree) := if sameThreshold then strong d else oneSign d

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 1 = ["ר\"ש"]) else
  false

theorem question (d : Degree) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context6bp22.drop 21).take 6 = ["עד", "שיהא", "ראשו", "ורובו", "דומה", "לאמו"] ∧
     (words.drop 2).take 8 = ["לאכילה", "מי", "בעי", "ר\"ש", "ראשו", "ורובו", "או", "לא"]) ∧
    (eating true d ≠ eating false d ↔ d = .single) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem scope :
    (inPassage «shimon-bar-yochai» = true ∧
     (context7ap1.drop 0).take 8 = ["אישתני", "מגמל", "שפיר", "דמי", "או", "דלמא", "לא", "שנא"] ∧
     (words.drop 19).take 6 = ["עד", "שיהא", "הוא", "שור", "ובכורו", "שור"] ∧
     (words.drop 25).take 8 = ["אבל", "לאכילה", "גמל", "הוא", "דאמר", "רחמנא", "דאסיר", "הא"]) ∧
    (eating true .none = eating false .none ∧ eating true .majorityWithHead = eating false .majorityWithHead ∧ strong .single = false ∧ oneSign .single = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeadMajorityAndOneSign
