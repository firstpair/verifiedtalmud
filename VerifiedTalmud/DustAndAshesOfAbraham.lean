import VerifiedTalmud.Catalog
/-! 88b:11–12. The first flag marks use in preparing a mitzva, the second benefit. Covering blood with earth prepares a mitzva but gives no benefit, so it is not listed. The first flag marks Abraham’s words “I am dust and ashes”, the second their humility. Rava says the reward came for what Abraham our father said, given in measure for his humility. -/
namespace Talmud.DustAndAshesOfAbraham
open Catalog

def paragraph11 : List String := ["וליחשוב", "נמי", "עפר", "כסוי", "הדם", "התם", "הכשר", "מצוה", "איכא", "הנאה", "ליכא"]
def paragraph12 : List String := ["ואמר", "רבא", "בשכר", "שאמר", "אברהם", "אבינו"]

def words : List String := paragraph11 ++ paragraph12
abbrev listedBenefit (mitzvaPreparation benefit : Bool) : Bool := mitzvaPreparation && benefit
abbrev rewarded (saidDustAndAshes humble : Bool) : Bool := saidDustAndAshes && humble

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 12).take 1 = ["רבא"]) else
  if p = «abraham» then decide ((words.drop 15).take 1 = ["אברהם"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 5).take 6 = ["התם", "הכשר", "מצוה", "איכא", "הנאה", "ליכא"]) ∧
    (listedBenefit p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 13).take 4 = ["בשכר", "שאמר", "אברהם", "אבינו"]) ∧
    (rewarded true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.DustAndAshesOfAbraham
