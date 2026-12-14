import VerifiedTalmud.Catalog
/-! 63b:5–6. Rabbi Yosei son of Rabbi Ḥanina, Rav Naḥman bar Yitzḥak, and Rav Naḥman bar Rav Ḥisda, who taught it in public. True means that the rebellious wife is consulted before the ruling is applied. Rava and Rav Huna bar Yehuda report opposite rulings. -/
namespace Talmud.RebelliousWifeConsulted
open Catalog

def paragraph5 : List String := ["דרש", "רב", "נחמן", "בר", "רב", "חסדא", "הלכה", "כרבותינו", "אמר", "רבא", "האי", "בורכא", "אמר", "ליה", "רב", "נחמן", "בר", "יצחק", "מאי", "בורכתיה", "אנא", "אמריתה", "ניהליה", "ומשמיה", "דגברא", "רבה", "אמריתה", "ניהליה", "ומנו", "רבי", "יוסי", "בר'", "חנינא"]
def paragraph6 : List String := ["ואיהו", "כמאן", "סבר", "כי", "הא", "דאתמר", "רבא", "אמר", "רב", "ששת", "הלכה", "נמלכין", "בה", "רב", "הונא", "בר", "יהודה", "אמר", "רב", "ששת", "הלכה", "אין", "נמלכין", "בה"]

def words : List String := paragraph5 ++ paragraph6
def report (p : Person) : Option Bool := if p = «rava» then some true else if p = «rav-huna-bar-yehuda» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-hisda» then decide ((words.drop 0).take 6 = ["דרש", "רב", "נחמן", "בר", "רב", "חסדא"]) else
  if p = «rava» then decide ((words.drop 8).take 4 = ["אמר", "רבא", "האי", "בורכא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 14).take 6 = ["רב", "נחמן", "בר", "יצחק", "מאי", "בורכתיה"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 29).take 4 = ["רבי", "יוסי", "בר'", "חנינא"]) else
  if p = «rav-sheshet» then decide ((words.drop 40).take 5 = ["אמר", "רב", "ששת", "הלכה", "נמלכין"]) else
  if p = «rav-huna-bar-yehuda» then decide ((words.drop 46).take 4 = ["רב", "הונא", "בר", "יהודה"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-nahman-b-hisda» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-huna-bar-yehuda» = true ∧
     (words.drop 20).take 8 = ["אנא", "אמריתה", "ניהליה", "ומשמיה", "דגברא", "רבה", "אמריתה", "ניהליה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-nahman-b-hisda» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-huna-bar-yehuda» = true ∧
     (words.drop 39).take 18 = ["רבא", "אמר", "רב", "ששת", "הלכה", "נמלכין", "בה", "רב", "הונא", "בר", "יהודה", "אמר", "רב", "ששת", "הלכה", "אין", "נמלכין", "בה"]) ∧
    (report «rava» = some true ∧ report «rav-huna-bar-yehuda» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RebelliousWifeConsulted
