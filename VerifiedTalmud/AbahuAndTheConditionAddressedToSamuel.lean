import VerifiedTalmud.Catalog
/-! 11a:21. In Rabbi Abahu’s reading, Samuel concealed nothing, yet the later account is taken as fulfillment. With fulfillment given, the conditional holds while its converse fails precisely when the condition was not met. Once concealment is ruled out, both fulfillment and nonfulfillment satisfy the one-way conditional. The later report supplies information that the conditional alone lacks. -/
namespace Talmud.AbahuAndTheConditionAddressedToSamuel
open Catalog

def words : List String := ["א\"ר", "אבהו", "קללת", "חכם", "אפילו", "על", "תנאי", "היא", "באה", "מנלן", "מעלי", "דקאמר", "ליה", "[עלי]", "לשמואל", "(שמואל", "א", "ג,", "יז)", "כה", "יעשה", "לך", "אלהים", "וכה", "יוסיף", "אם", "תכחד", "ממני", "דבר", "ואף", "על", "גב", "דכתיב", "(שמואל", "א", "ג,", "יח)", "ויגד", "לו", "שמואל", "את", "כל", "הדברים", "ולא", "כחד", "ממנו", "[ואפ\"ה]", "כתיב", "(שמואל", "א", "ח,", "ג)", "ולא", "הלכו", "בניו", "בדרכיו", "וגו'"]

def conditional (withheld outcome : Bool) := !withheld || outcome

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 1 = ["אבהו"]) else
  if p = «eli» then decide ((words.drop 10).take 1 = ["מעלי"]) else
  if p = «samuel-(prophet)» then decide ((words.drop 14).take 1 = ["לשמואל"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «eli» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     (words.drop 25).take 4 = ["אם", "תכחד", "ממני", "דבר"] ∧
     (words.drop 37).take 9 = ["ויגד", "לו", "שמואל", "את", "כל", "הדברים", "ולא", "כחד", "ממנו"] ∧
     (words.drop 52).take 4 = ["ולא", "הלכו", "בניו", "בדרכיו"]) ∧
    ((conditional w true = true ∧ conditional true w = false) ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «eli» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     (words.drop 2).take 7 = ["קללת", "חכם", "אפילו", "על", "תנאי", "היא", "באה"] ∧
     (words.drop 43).take 3 = ["ולא", "כחד", "ממנו"]) ∧
    (conditional false true = conditional false false ∧ ¬ ∃ f : Bool → Bool, ∀ o, f (conditional false o) = o) := by
  refine ⟨by decide, ?_⟩
  refine ⟨rfl,?_⟩; rintro ⟨f,h⟩; have e := (h true).symm.trans (h false); contradiction

end Talmud.AbahuAndTheConditionAddressedToSamuel
