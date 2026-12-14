import VerifiedTalmud.Catalog
/-! 23b:14–15. The first flag marks an eye in the place where an eye belongs, at the side; the second marks an esophagus that is not sealed. A punctured esophagus still leaves a human form; a sealed one does not. -/
namespace Talmud.OneEyeAndSealedEsophagus
open Catalog

def paragraph14 : List String := ["אמר", "רבא", "נברא", "בעין", "אחת", "ובירך", "אחד", "מן", "הצד", "אמו", "טמאה", "באמצע", "אמו", "טהורה"]
def paragraph15 : List String := ["אמר", "רבא", "ושטו", "נקוב", "אמו", "טמאה", "ושטו", "אטום", "אמו", "טהורה"]

def words : List String := paragraph14 ++ paragraph15
abbrev humanForm (eyeAtSide gulletOpen : Bool) : Bool := eyeAtSide && gulletOpen

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 7 = ["מן", "הצד", "אמו", "טמאה", "באמצע", "אמו", "טהורה"]) ∧
    (humanForm s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 8 = ["ושטו", "נקוב", "אמו", "טמאה", "ושטו", "אטום", "אמו", "טהורה"]) ∧
    (humanForm true g = g ∧ humanForm false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.OneEyeAndSealedEsophagus
