import VerifiedTalmud.Catalog
/-! 11b:2–3. The flag selects the pair of tannaim. The first pair has the animal sold and its proceeds non-sacred apart from the value of the limb. Rabbi Yose and Rabbi Shimon derive this from the words that it shall be holy. -/
namespace Talmud.LimbConsecratedAsBurntOffering
open Catalog

def paragraph2 : List String := ["יכול", "תצא", "לחולין", "ת\"ל", "יהיה", "קדש", "הא", "כיצד", "תמכר", "לצרכי", "עולות", "ודמיה", "חולין", "חוץ", "מדמי", "אבר", "שבה", "דברי", "רבי", "מאיר", "ורבי", "יהודה"]
def paragraph3 : List String := ["ור'", "יוסי", "ור'", "שמעון", "אומר", "מנין", "לאומר", "רגלה", "של", "זו", "עולה", "שכולה", "עולה", "שנאמר", "כל", "אשר", "יתן", "ממנו", "לה", "כשהוא", "אומר", "יהיה", "קדש", "לרבות", "את", "כולה"]

def words : List String := paragraph2 ++ paragraph3
abbrev wholeHoly (secondPair : Bool) := secondPair

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 18).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 2 = ["ורבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 22).take 2 = ["ור'", "יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 24).take 2 = ["ור'", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 4 = ["חוץ", "מדמי", "אבר", "שבה"]) ∧
    (wholeHoly false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 33).take 2 = ["שכולה", "עולה"]) ∧
    (wholeHoly s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LimbConsecratedAsBurntOffering
