import VerifiedTalmud.Catalog
/-! 94b:11–13. The flags mark that the practical difference according to Rava is the mother-in-law after death, and that the mishna states it. If that were the difference, the mishna should have listed his mother-in-law too. The flags mark an intentional act and a rabbinic decree. A wife who acted intentionally is forbidden by Torah law, and the Sages decreed for an unwitting one; here neither applies to his own wife. -/
namespace Talmud.RavaOnTheMotherInLawAfterDeath
open Catalog

def paragraph11 : List String := ["אלא", "לרבא", "דאמר", "חמותו", "לאחר", "מיתה", "איכא", "בינייהו", "ליתני", "נמי", "חמותו"]
def paragraph12 : List String := ["אמר", "ליה", "נהי", "דמיעטה", "קרא", "משרפה", "מאיסורא", "מי", "מיעטה", "קרא"]
def paragraph13 : List String := ["ותאסר", "בשכיבה", "דאחותה", "מידי", "דהוה", "אאשה", "שהלך", "בעלה", "למ\"ה", "לא", "דמי", "אשתו", "דבמזיד", "אסירא", "מדאוריי'", "בשוגג", "גזרו", "בה", "רבנן"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev listShouldInclude (ravaDifference stated : Bool) : Bool := ravaDifference && !stated
abbrev wifeForbidden (intentional rabbinicDecree : Bool) : Bool := intentional || rabbinicDecree

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["לרבא"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 3 = ["ליתני", "נמי", "חמותו"]) ∧
    (listShouldInclude r s = true ↔ r = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (i d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 33).take 2 = ["דבמזיד", "אסירא"]) ∧
    (wifeForbidden i d = true ↔ i = true ∨ d = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases d <;> decide

end Talmud.RavaOnTheMotherInLawAfterDeath
