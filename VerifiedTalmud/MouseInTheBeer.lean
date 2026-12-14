import VerifiedTalmud.Catalog
/-! 68b:11–13. The flags mark a detrimental taste and the special novelty of the creeping creature. Without the novelty a detrimental taste would be permitted. -/
namespace Talmud.MouseInTheBeer
open Catalog

def paragraph11 : List String := ["ההוא", "עכברא", "דנפל", "לחביתא", "דשיכרא", "אסריה", "רב", "לההוא", "שיכרא", "אמרוה", "רבנן", "קמיה", "דרב", "ששת", "נימא", "קסבר", "נט\"ל", "אסור"]
def paragraph12 : List String := ["אמר", "להו", "רב", "ששת", "בעלמא", "סבר", "רב", "נט\"ל", "מותר", "והכא", "חידוש", "הוא", "דהא", "מימאס", "מאיס", "ובדילי", "אינשי", "מיניה", "ואפילו", "הכי", "אסריה", "רחמנא", "הלכך", "נט\"ל", "נמי", "אסור"]
def paragraph13 : List String := ["אמרו", "ליה", "רבנן", "לרב", "ששת", "אלא", "מעתה", "ליטמא", "לח", "ויבש", "אלמה", "תנן", "מטמאין", "לחים", "ואין", "מטמאין", "יבשים"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev forbidden (detrimentalTaste novelty : Bool) := !detrimentalTaste || novelty

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 2 = ["אסריה", "רב"]) else
  if p = «rav-sheshet» then decide ((words.drop 12).take 2 = ["דרב", "ששת"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 5).take 4 = ["אסריה", "רב", "לההוא", "שיכרא"]) ∧
    (forbidden d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 27).take 3 = ["והכא", "חידוש", "הוא"]) ∧
    (forbidden true n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.MouseInTheBeer
