import VerifiedTalmud.Catalog
/-! 32a:3–5. Rav Huna compares the case to the Mishnah of the beam and the barrel, where each walked with permission. The first flag selects Rava’s view, the second marks the active party. The asker, Rabba bar Natan, has no catalog entry. Rava argues a fortiori from one who enters a forest: the husband enters another’s domain and acts, so he is liable; the wife does no act of damage. -/
namespace Talmud.HusbandWhoInjuresHisWife
open Catalog

def paragraph3 : List String := ["גמ׳", "בעא", "מיניה", "רבה", "בר", "נתן", "מרב", "הונא", "המזיק", "את", "אשתו", "בתשמיש", "המטה", "מהו", "כיון", "דברשות", "קעביד", "פטור", "או", "דלמא", "איבעי", "ליה", "לעיוני"]
def paragraph4 : List String := ["א\"ל", "תניתוה", "שלזה", "רשות", "להלך", "ולזה", "רשות", "להלך"]
def paragraph5 : List String := ["אמר", "רבא", "ק\"ו", "ומה", "יער", "שזה", "לרשותו", "נכנס", "וזה", "לרשותו", "נכנס", "נעשה", "כמי", "שנכנס", "לרשות", "חבירו", "וחייב", "זה", "שלרשות", "חבירו", "נכנס", "לא", "כל", "שכן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev liable (ravaView activeActor : Bool) := ravaView && activeActor

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 6).take 2 = ["מרב", "הונא"]) else
  if p = «rava» then decide ((words.drop 32).take 1 = ["רבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     (words.drop 25).take 6 = ["שלזה", "רשות", "להלך", "ולזה", "רשות", "להלך"]) ∧
    (liable false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     (words.drop 48).take 7 = ["זה", "שלרשות", "חבירו", "נכנס", "לא", "כל", "שכן"]) ∧
    (liable true true = true ∧ liable r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HusbandWhoInjuresHisWife
