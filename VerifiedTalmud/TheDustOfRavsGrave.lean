import VerifiedTalmud.Catalog
/-! 47b:7–8. It is natural ground, and natural ground does not become forbidden. The first flag marks ground attached in its natural state, the second its comparison to a forbidden object (a grave or an idol); attached ground is not forbidden. “Their gods upon the mountains”, not the mountains as their gods: attached things are not forbidden, but a detached object of worship is. -/
namespace Talmud.TheDustOfRavsGrave
open Catalog

def paragraph7 : List String := ["קבריה", "דרב", "הוו", "שקלי", "מיניה", "עפרא", "לאישתא", "בת", "יומא", "אתו", "אמרו", "ליה", "לשמואל", "אמר", "להו", "יאות", "עבדין", "קרקע", "עולם", "הוא", "וקרקע", "עולם", "אינה", "נאסרת", "דכתיב", "(מלכים", "ב", "כג,", "ו)", "וישלך", "את", "עפרה", "על", "קבר", "בני", "העם", "מקיש", "קבר", "בני", "העם", "לעבודת", "כוכבים"]
def paragraph8 : List String := ["מה", "עבודת", "כוכבים", "במחובר", "לא", "מיתסרא", "דכתיב", "(דברים", "יב,", "ב)", "אשר", "אתם", "יורשים", "אותם", "את", "אלהיהם", "על", "ההרים", "הרמים", "על", "ההרים", "אלהיהם", "ולא", "ההרים", "אלהיהם", "הכא", "נמי", "במחובר", "לא", "מיתסר"]

def words : List String := paragraph7 ++ paragraph8
abbrev benefitForbidden (attached worshipped : Bool) : Bool := !attached && worshipped

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["קבריה", "דרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 1 = ["לשמואל"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 7 = ["קרקע", "עולם", "הוא", "וקרקע", "עולם", "אינה", "נאסרת"]) ∧
    (benefitForbidden true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 61).take 6 = ["על", "ההרים", "אלהיהם", "ולא", "ההרים", "אלהיהם"]) ∧
    (benefitForbidden false true = true ∧ benefitForbidden true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDustOfRavsGrave
