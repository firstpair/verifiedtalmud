import VerifiedTalmud.Catalog
/-! 89a:5–6. True marks a tilt for the buyer. False marks exact balance. Either departure fails this rule. Adjustment means the corresponding decrease or increase described for the deviation. This tests the weighing rule only. -/
namespace Talmud.LocalWeighingAndPriceAdjustments
open Catalog

def paragraph5 : List String := ["ת\"ר", "מנין", "שאין", "מעיינין", "במקום", "שמכריעין", "ואין", "מכריעין", "במקום", "שמעיינין", "ת\"ל", "אבן", "שלמה"]
def paragraph6 : List String := ["ומנין", "שאם", "אמר", "הריני", "מעיין", "במקום", "שמכריעין", "ולפחות", "לו", "מן", "הדמים", "והריני", "מכריע", "במקום", "שמעיינין", "ולהוסיף", "לו", "על", "הדמים", "שאין", "שומעין", "לו", "ת\"ל", "אבן", "שלמה", "וצדק"]

def words : List String := paragraph5 ++ paragraph6
abbrev conforms (localTilt actualTilt _adjustPrice : Bool) := localTilt == actualTilt

theorem textualCase (t : Bool) :
    ((words.drop 2).take 8 = ["שאין", "מעיינין", "במקום", "שמכריעין", "ואין", "מכריעין", "במקום", "שמעיינין"]) ∧
    (conforms t (!t) false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t a : Bool) :
    ((words.drop 20).take 4 = ["ולפחות", "לו", "מן", "הדמים"] ∧
     (words.drop 28).take 7 = ["ולהוסיף", "לו", "על", "הדמים", "שאין", "שומעין", "לו"]) ∧
    (conforms t (!t) a = false ∧ conforms t t false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> decide

end Talmud.LocalWeighingAndPriceAdjustments
