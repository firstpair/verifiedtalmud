import VerifiedTalmud.Catalog
/-! 5b:14–17. True marks bodily sanctity. The Mishnah’s teacher starts with value, while Rabbi Yose starts with the body. Allow the stated transfer to the opposite domain. The repeated firstborn wording is assigned separately to Yose son of Hanina by the Mishnah’s teacher. -/
namespace Talmud.OppositeDirectionsOfFirstbornInference
open Catalog

def paragraph14 : List String := ["יכול", "אפי'", "יש", "בו", "מקצת", "סימנין", "ת\"ל", "אך", "חלק"]
def paragraph15 : List String := ["במאי", "קמיפלגי", "תנא", "דידן", "סבר", "גלי", "רחמנא", "בקדושת", "דמים", "וה\"ה", "בקדושת", "הגוף"]
def paragraph16 : List String := ["ור'", "יוסי", "סבר", "גלי", "רחמנא", "בקדושת", "הגוף", "וה\"ה", "בקדושת", "דמים", "וגמר", "קדושת", "דמים", "מקדושת", "הגוף"]
def paragraph17 : List String := ["ותנא", "דידן", "האי", "בכור", "בכור", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכדר'", "יוסי", "בר'", "חנינא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev explicitRule (yose bodily : Bool) := yose == bodily
abbrev reached (yose bodily : Bool) := explicitRule yose bodily || explicitRule yose (!bodily)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 21).take 2 = ["ור'", "יוסי"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 46).take 4 = ["לכדר'", "יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 11).take 7 = ["תנא", "דידן", "סבר", "גלי", "רחמנא", "בקדושת", "דמים"] ∧
     (words.drop 21).take 7 = ["ור'", "יוסי", "סבר", "גלי", "רחמנא", "בקדושת", "הגוף"]) ∧
    (explicitRule false b = !b ∧ explicitRule true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 31).take 5 = ["וגמר", "קדושת", "דמים", "מקדושת", "הגוף"] ∧
     (words.drop 38).take 6 = ["האי", "בכור", "בכור", "מאי", "עביד", "ליה"]) ∧
    (reached true b = true ∧ reached false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OppositeDirectionsOfFirstbornInference
