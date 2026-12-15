import VerifiedTalmud.Catalog
/-! 36a:3–4. The flags mark a rabbinic matter and a doubt. Impurity has a Torah basis, so Rabbi Yosei is stringent there; he holds Shabbat boundaries to be rabbinic, so a doubt there is resolved leniently. The flags mark a doubtful eruv and the testimony of the five elders. Rabbi Yosei reports that Avtolmos testified in the name of five elders that a doubtful eruv is valid, so this ruling is his teacher’s tradition. -/
namespace Talmud.DoubtfulEruvIsValid
open Catalog

def paragraph3 : List String := ["אמר", "רב", "הונא", "בר", "חיננא", "שאני", "טומאה", "הואיל", "ויש", "לה", "עיקר", "מן", "התורה", "שבת", "נמי", "דאורייתא", "היא", "קסבר", "ר'", "יוסי", "תחומין", "דרבנן"]
def paragraph4 : List String := ["ואיבעית", "אימא", "הא", "דידיה", "הא", "דרביה", "דיקא", "נמי", "דקתני", "א\"ר", "יוסי", "אבטולמוס", "העיד", "משום", "חמשה", "זקנים", "שספק", "עירוב", "כשר", "ש\"מ"]

def words : List String := paragraph3 ++ paragraph4
abbrev lenientInDoubt (rabbinic doubtful : Bool) : Bool := doubtful && rabbinic
abbrev eruvValid (doubtful fiveElders : Bool) : Bool := !doubtful || fiveElders

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chinana» then decide ((words.drop 1).take 4 = ["רב", "הונא", "בר", "חיננא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 18).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 5).take 8 = ["שאני", "טומאה", "הואיל", "ויש", "לה", "עיקר", "מן", "התורה"]) ∧
    (lenientInDoubt false true = false ∧ lenientInDoubt true true = true ∧ lenientInDoubt r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 38).take 3 = ["שספק", "עירוב", "כשר"]) ∧
    (eruvValid true true = true ∧ eruvValid false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DoubtfulEruvIsValid
