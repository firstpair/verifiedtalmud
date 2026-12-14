import VerifiedTalmud.Catalog
/-! 39a:14–16. A true flag marks Rav Naḥman’s view that the water follows the one for whom it was drawn. The sentence says one holds the well is ownerless and one holds it is jointly owned, without names. Either assignment satisfies its wording. -/
namespace Talmud.DrawnWaterLimits
open Catalog

def paragraph14 : List String := ["ושל", "עולי", "בבל", "כרגלי", "הממלא:", "אתמר", "מילא", "ונתן", "לחבירו", "רב", "נחמן", "אמר", "כרגלי", "מי", "שנתמלאו", "לו", "רב", "ששת", "אמר", "כרגלי", "הממלא"]
def paragraph15 : List String := ["במאי", "קא", "מיפלגי", "מר", "סבר", "בירא", "דהפקרא", "הוא", "ומר", "סבר", "בירא", "דשותפי", "הוא"]
def paragraph16 : List String := ["איתיביה", "רבא", "לרב", "נחמן", "הריני", "עליך", "חרם", "המודר", "אסור"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev followsRecipient (nahmanView : Bool) := nahmanView
abbrev fits (a b : Bool) := a != b

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 10).take 1 = ["נחמן"]) else
  if p = «rav-sheshet» then decide ((words.drop 17).take 1 = ["ששת"]) else
  if p = «rava» then decide ((words.drop 35).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 12 = ["רב", "נחמן", "אמר", "כרגלי", "מי", "שנתמלאו", "לו", "רב", "ששת", "אמר", "כרגלי", "הממלא"]) ∧
    (followsRecipient a ≠ followsRecipient b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 24).take 10 = ["מר", "סבר", "בירא", "דהפקרא", "הוא", "ומר", "סבר", "בירא", "דשותפי", "הוא"]) ∧
    (fits a b = true → fits b a = true ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DrawnWaterLimits
