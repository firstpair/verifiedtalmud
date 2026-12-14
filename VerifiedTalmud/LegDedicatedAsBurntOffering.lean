import VerifiedTalmud.Catalog
/-! 5a:1–3. The first flag selects the first view of the baraita, whose author is abbreviated in the text; Rabbi Yehuda and Rabbi Yosei extend the sanctity to the whole animal. The price is split into the value of the limb and the rest. -/
namespace Talmud.LegDedicatedAsBurntOffering
open Catalog

def paragraph1 : List String := ["רגלה", "של", "זו", "עולה", "יכול", "תהא", "כולה", "עולה", "תלמוד", "לומר", "(ויקרא", "כז,", "ט)", "כל", "אשר", "יתן", "ממנו", "לה'", "יהיה", "קדש", "ממנו", "קודש", "ולא", "כולה", "קודש"]
def paragraph2 : List String := ["יכול", "תצא", "לחולין", "ת\"ל", "יהיה", "בהוייתה", "תהא", "הא", "כיצד", "תמכר", "לצורכי", "עולות", "ודמיה", "חולין", "חוץ", "מדמי", "אותו", "אבר", "שבה", "דברי", "ר\"מ"]
def paragraph3 : List String := ["רבי", "יהודה", "ורבי", "יוסי", "ור\"ש", "אומרים", "מנין", "לאומר", "רגלה", "של", "זו", "עולה", "שכולה", "עולה", "תלמוד", "לומר", "כל", "אשר", "יתן", "ממנו", "לה'", "יהיה", "קדש", "לרבות", "את", "כולה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev wholeIsOffering (firstView legOnly : Bool) := !(firstView && legOnly)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 46).take 4 = ["רבי", "יהודה", "ורבי", "יוסי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 48).take 2 = ["ורבי", "יוסי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 52).take 8 = ["מנין", "לאומר", "רגלה", "של", "זו", "עולה", "שכולה", "עולה"]) ∧
    (wholeIsOffering v true = false ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (price limb rest : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 37).take 7 = ["ודמיה", "חולין", "חוץ", "מדמי", "אותו", "אבר", "שבה"]) ∧
    (price = limb + rest → price - limb = rest) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LegDedicatedAsBurntOffering
