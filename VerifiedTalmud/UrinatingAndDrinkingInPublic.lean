import VerifiedTalmud.Catalog
/-! 44b:2. The first flag marks urination as against drinking, the second a public place. Holding back urine harms the body, so it is not deferred. Drinking in public is deferred; in private it is not. -/
namespace Talmud.UrinatingAndDrinkingInPublic
open Catalog

def words : List String := ["גמ׳", "אמר", "רבי", "אבא", "בריה", "דרבי", "חייא", "בר", "אבא", "משתינין", "מים", "בפני", "רבים", "ואין", "שותין", "מים", "בפני", "רבים", "ותניא", "נמי", "הכי", "משתינין", "מים", "בפני", "רבים", "ואין", "שותין", "מים", "בפני", "רבים", "ומעשה", "באחד", "שביקש", "להשתין", "מים", "ולא", "השתין", "ונמצא", "כריסו", "צבה"]

abbrev shouldDefer (urinating inPublic : Bool) : Bool := inPublic && !urinating

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba-b-r-hiyya-b-abba» then decide ((words.drop 2).take 7 = ["רבי", "אבא", "בריה", "דרבי", "חייא", "בר", "אבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     (words.drop 9).take 4 = ["משתינין", "מים", "בפני", "רבים"]) ∧
    (shouldDefer true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     (words.drop 13).take 5 = ["ואין", "שותין", "מים", "בפני", "רבים"]) ∧
    (shouldDefer false true = true ∧ shouldDefer false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UrinatingAndDrinkingInPublic
