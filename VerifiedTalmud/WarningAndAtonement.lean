import VerifiedTalmud.Catalog
/-! 26a:4–6. The comparison starts with an outstanding definite offering obligation. The later warning distinction concerns the bodily penalty. Assume the other conditions for liability. After Yom Kippur the penalty remains in the warned case. In the unwarned case it never attached. -/
namespace Talmud.WarningAndAtonement
open Catalog

def paragraph4 : List String := ["סלקא", "דעתך", "אמינא", "התם", "ממונא", "הוא", "אבל", "הכא", "דגופא", "הוא", "אימא", "לא", "קמ\"ל"]
def paragraph5 : List String := ["והא", "אנן", "תנן", "הודע", "ולא", "הודע", "עשה", "ולא", "תעשה"]
def paragraph6 : List String := ["לא", "קשיא", "הא", "דאתרו", "ביה", "הא", "דלא", "אתרו", "ביה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev survives142 (financial warned : Bool) := financial || warned

theorem textualCase (w : Bool) :
    ((words.drop 3).take 7 = ["התם", "ממונא", "הוא", "אבל", "הכא", "דגופא", "הוא"]) ∧
    (survives142 true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    ((words.drop 22).take 9 = ["לא", "קשיא", "הא", "דאתרו", "ביה", "הא", "דלא", "אתרו", "ביה"]) ∧
    (survives142 false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WarningAndAtonement
