import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 6a:4. Contrast the proposed one-heir restriction for substitution with a rule allowing joint redemption of tithe. Only positive counts represent actual heirs. If the father could already act in partnership, the joint test stays satisfied under any increase in a positive number of heirs. The singleton test fails on adding even one to one. -/
namespace Talmud.HeirsAndRedemptionOfTithe
open Catalog

def words : List String := ["שאני", "מעשר", "דגבי", "אבוהון", "נמי", "איתיה", "בשותפות"]
def context6ap3 : List String := ["מתקיף", "לה", "רב", "יעקב", "מנהר", "פקוד", "אלא", "מעתה", "גבי", "מעשר", "דכתיב", "(ויקרא", "כז,", "לא)", "ואם", "גאל", "יגאל", "לרבות", "את", "היורש", "הכי", "נמי", "אחד", "גואל", "ואין", "שנים", "גואלין"]
def context6ap2 : List String := ["שאני", "התם", "דאמר", "קרא", "(ויקרא", "כז,", "י)", "אם", "המר", "ימיר", "לרבות", "את", "היורש", "אחד", "ממיר", "ואין", "שנים", "ממירין"]


def eligible (jointAllowed : Bool) (count : Nat) :=
  decide (0 < count) && (jointAllowed || decide (count = 1))

def inPassage (p : Person) : Bool :=
  if p = «rav-yaakov-of-nehar-pekod» then decide ((context6ap3.drop 2).take 4 = ["רב", "יעקב", "מנהר", "פקוד"]) else
  false

theorem twoHeirs (n : Nat) :
    (inPassage «rav-yaakov-of-nehar-pekod» = true ∧
     (context6ap2.drop 13).take 5 = ["אחד", "ממיר", "ואין", "שנים", "ממירין"] ∧
     (context6ap3.drop 22).take 5 = ["אחד", "גואל", "ואין", "שנים", "גואלין"] ∧
     (words.drop 0).take 2 = ["שאני", "מעשר"]) ∧
    (eligible false n ≠ eligible true n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [eligible] <;> omega

theorem priorJointCapacity (n k : Nat) :
    (inPassage «rav-yaakov-of-nehar-pekod» = true ∧
     (words.drop 2).take 5 = ["דגבי", "אבוהון", "נמי", "איתיה", "בשותפות"]) ∧
    (0 < n → eligible true (n+k) = true ∧ eligible false (1+1) = false) := by
  refine ⟨by decide, ?_⟩
  simp [eligible] <;> omega

end Talmud.HeirsAndRedemptionOfTithe
