import VerifiedTalmud.Catalog
/-! 132b:11–12. The first flag selects Rava’s view; the second marks a boy past his eighth day who is not yet an adult. Abaye derives this boy from the common feature of the adult and the infant, both of whom the verse covers. The first flag selects Rava’s view; the second marks circumcision at its proper time. Rava derives that case from an a fortiori argument from Shabbat, so the verse is left for the others. -/
namespace Talmud.BetweenAdultAndInfantCircumcision
open Catalog

def paragraph11 : List String := ["אמר", "אביי", "אתיא", "מביניא", "מגדול", "לא", "אתיא", "שכן", "ענוש", "כרת", "מקטן", "לא", "אתיא", "שכן", "מילה", "בזמנה", "הצד", "השוה", "שבהן", "שכן", "נימולין", "ודוחין", "את", "הצרעת", "אף", "כל", "שנימולין", "דוחין", "את", "הצרעת"]
def paragraph12 : List String := ["רבא", "אמר", "מילה", "בזמנה", "דוחה", "לא", "צריכא", "קרא", "מק\"ו", "אתיא", "ומה", "שבת", "דחמירא", "דוחה", "צרעת", "לא", "כל", "שכן"]

def words : List String := paragraph11 ++ paragraph12
abbrev fromBothSources (rava middle : Bool) : Bool := middle && !rava
abbrev needsVerse (rava onTime : Bool) : Bool := !(rava && onTime)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 30).take 1 = ["רבא"]) else
  false

theorem textualCase (r m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 3 = ["אתיא", "מביניא", "מגדול"]) ∧
    (fromBothSources r m = true ↔ (r = false ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases m <;> decide

theorem consequence (t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 32).take 6 = ["מילה", "בזמנה", "דוחה", "לא", "צריכא", "קרא"]) ∧
    (needsVerse true t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BetweenAdultAndInfantCircumcision
