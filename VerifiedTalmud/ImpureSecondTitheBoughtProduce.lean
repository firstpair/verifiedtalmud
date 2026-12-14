import VerifiedTalmud.Catalog
/-! 112b:15. “Carry it” means eating; produce that cannot be eaten because it is impure may be redeemed even in Jerusalem, unless it was bought with tithe money. The first flag marks impurity, the second purchase. The baraita speaks of produce purchased with second-tithe money, which is not redeemed. -/
namespace Talmud.ImpureSecondTitheBoughtProduce
open Catalog

def words : List String := ["ולפרקיה", "דא\"ר", "אלעזר", "מניין", "למעשר", "שני", "שנטמא", "שפודין", "אותו", "אפילו", "בירושלים", "ת\"ל", "(דברים", "יד,", "כד)", "לא", "תוכל", "שאתו", "ואין", "שאת", "אלא", "אכילה", "שנאמר", "(בראשית", "מג,", "לד)", "וישא", "משאת", "מאת", "פניו", "הכא", "במאי", "עסקינן", "בלקוח"]

abbrev redeemable (impure purchased : Bool) := impure && !purchased

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 3 = ["אלעזר", "מניין", "למעשר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 8 = ["מניין", "למעשר", "שני", "שנטמא", "שפודין", "אותו", "אפילו", "בירושלים"]) ∧
    (redeemable true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 30).take 4 = ["הכא", "במאי", "עסקינן", "בלקוח"]) ∧
    (redeemable i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ImpureSecondTitheBoughtProduce
