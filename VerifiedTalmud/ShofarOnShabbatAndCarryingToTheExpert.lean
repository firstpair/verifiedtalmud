import VerifiedTalmud.Catalog
/-! 29b:10–11. The first flag marks Torah permission, the second the rabbinic decree. Following Rabba, the decree guards against carrying the shofar to an expert in the public domain. Mitzvot: 0 shofar, 1 lulav, 2 the Megilla. The second flag marks a mitzva whose performance one may go to learn from an expert. -/
namespace Talmud.ShofarOnShabbatAndCarryingToTheExpert
open Catalog

def paragraph10 : List String := ["אלא", "אמר", "רבא", "מדאורייתא", "מישרא", "שרי", "ורבנן", "הוא", "דגזור", "ביה", "כדרבה", "דאמר", "רבה", "הכל", "חייבין", "בתקיעת", "שופר", "ואין", "הכל", "בקיאין", "בתקיעת", "שופר", "גזירה", "שמא", "יטלנו", "בידו", "וילך", "אצל", "הבקי", "ללמוד", "ויעבירנו", "ד'", "אמות", "ברה\"ר"]
def paragraph11 : List String := ["והיינו", "טעמא", "דלולב", "והיינו", "טעמא", "דמגילה:"]

def words : List String := paragraph10 ++ paragraph11
abbrev sounded (torahPermits decree : Bool) : Bool := torahPermits && !decree
abbrev decreeApplies (mitzva : Nat) (needsExpert : Bool) : Bool := needsExpert && decide (mitzva ≤ 2)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 10).take 1 = ["כדרבה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 3).take 7 = ["מדאורייתא", "מישרא", "שרי", "ורבנן", "הוא", "דגזור", "ביה"]) ∧
    (sounded true d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 34).take 5 = ["והיינו", "טעמא", "דלולב", "והיינו", "טעמא"]) ∧
    (decreeApplies 1 true = true ∧ decreeApplies 2 true = true ∧ decreeApplies 3 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShofarOnShabbatAndCarryingToTheExpert
