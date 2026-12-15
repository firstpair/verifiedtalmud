import VerifiedTalmud.Catalog
/-! 25b:1–2. The first flag marks that consecrated items have more stringencies, the second that eating them impure incurs karet. The first answer counts the stringencies, so consecrated items are stricter whatever the second. The first flag marks impure teruma, the second that it is being burned. Pure teruma is given to the priest, not for its light; so impure teruma may be used while it burns. -/
namespace Talmud.TerumaBurnedNotForItsLight
open Catalog

def paragraph1 : List String := ["ואין", "לה", "פדיון", "ואסורה", "לזרים", "הנך", "נפישן"]
def paragraph2 : List String := ["ואיבעית", "אימא", "קדש", "חמור", "שכן", "ענוש", "כרת", "רב", "נחמן", "בר", "יצחק", "אמר", "אמר", "קרא", "(דברים", "יח,", "ד)", "תתן", "לו", "לו", "ולא", "לאורו", "מכלל", "דבת", "אורו", "הוא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev stricter (moreStringencies karet : Bool) : Bool := moreStringencies || karet
abbrev mayBenefit (impureTeruma burning : Bool) : Bool := impureTeruma && burning

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 14).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 5).take 2 = ["הנך", "נפישן"]) ∧
    (stricter true k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 26).take 3 = ["לו", "ולא", "לאורו"]) ∧
    (mayBenefit true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TerumaBurnedNotForItsLight
