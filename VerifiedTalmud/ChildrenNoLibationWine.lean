import VerifiedTalmud.Catalog
/-! 57b:1–4. The flag says whether knowing idolatry. Not. -/
namespace Talmud.ChildrenNoLibationWine
open Catalog

def paragraph1 : List String := ["בשוק", "טמא", "ואמרי", "לה", "טהור", "יינן", "גדולים", "עושין", "יין", "נסך", "קטנים", "אין", "עושין", "יין", "נסך", "אלו", "הן", "גדולים", "ואלו", "הן", "קטנים", "גדולים", "שיודעין", "בטיב", "עבודת", "כוכבים", "ומשמשיה", "קטנים", "שאין", "יודעין", "בטיב", "עבודת", "כוכבים", "ומשמשיה"]
def paragraph2 : List String := ["קתני", "מיהת", "מלו", "ולא", "טבלו", "אין", "מלו", "וטבלו", "לא", "תרגמה", "אבני", "שפחות"]
def paragraph3 : List String := ["הא", "וכן", "קתני", "ארוקן", "ומדרסן"]
def paragraph4 : List String := ["הניחא", "למאן", "דאמר", "טמא", "אלא", "למ\"ד", "טהור", "מאי", "איכא", "למימר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev libation5269 (knows : Bool) : Bool := knows

theorem textualCase  :
    ((words.drop 6).take 4 = ["גדולים", "עושין", "יין", "נסך"]) ∧
    (libation5269 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["קטנים", "אין", "עושין", "יין", "נסך"]) ∧
    (libation5269 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChildrenNoLibationWine
