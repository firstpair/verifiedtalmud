import VerifiedTalmud.Catalog
/-! 26a:8–10. At Rosh Hashanah 26a:7 Ulla invokes Hisda. Assume a relevant association. Blood has changed form and the Ark is already present. Hold adornment fixed to isolate the first two replies. The spoon and pan are brought in without serving as personal adornment. Compare requiring adornment with omitting that test. -/
namespace Talmud.ThreeChallengesToTheAccuserAnalogy
open Catalog

def paragraph8 : List String := ["ולא", "והא", "איכא", "דם", "פר", "הואיל", "ואשתני", "אשתני"]
def paragraph9 : List String := ["והא", "איכא", "ארון", "וכפורת", "וכרוב", "חוטא", "בל", "יקריב", "קאמרינן"]
def paragraph10 : List String := ["והא", "איכא", "כף", "ומחתה", "חוטא", "בל", "יתנאה", "קא", "אמרינן"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
def context26ap7 : List String := ["עולא", "אמר", "היינו", "טעמא", "דרבנן", "כדרב", "חסדא", "דאמר", "רב", "חסדא", "מפני", "מה", "אין", "כהן", "גדול", "נכנס", "בבגדי", "זהב", "לפני", "ולפנים", "לעבוד", "עבודה", "לפי", "שאין", "קטיגור", "נעשה", "סניגור"]
abbrev objection1937 (changed brought adorned : Bool) := !changed && brought && adorned
def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context26ap7.drop 0).take 1 = ["עולא"]) else
  if p = «rav-chisda» then decide ((context26ap7.drop 8).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (c b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 3).take 5 = ["דם", "פר", "הואיל", "ואשתני", "אשתני"] ∧
     (words.drop 10).take 7 = ["ארון", "וכפורת", "וכרוב", "חוטא", "בל", "יקריב", "קאמרינן"]) ∧
    (objection1937 c b true = false ↔ c = true ∨ b = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

theorem consequence (c b a : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 17).take 9 = ["והא", "איכא", "כף", "ומחתה", "חוטא", "בל", "יתנאה", "קא", "אמרינן"]) ∧
    (objection1937 c b true ≠ objection1937 c b a ↔ c = false ∧ b = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> cases a <;> decide

end Talmud.ThreeChallengesToTheAccuserAnalogy
