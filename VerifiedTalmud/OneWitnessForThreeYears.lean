import VerifiedTalmud.Catalog
/-! 33b:7–8. The numbers are the witnesses and the years of use attested. He brought one witness to three years of use; three years with two witnesses would establish possession, but one witness does not. With the same numbers: before Rabbi Ammi, with Rabbi Abba sitting before him, one witness said the metal was snatched, and the snatcher said he took his own. One witness alone proves nothing, so the ruling turns on the oath, as the Gemara goes on to explain; the Rabbis before Abaye compared the two cases. -/
namespace Talmud.OneWitnessForThreeYears
open Catalog

def paragraph7 : List String := ["ההוא", "דאמר", "לחבריה", "מאי", "בעית", "בהאי", "ארעא", "א\"ל", "מינך", "זבנית", "ואכלתיה", "שני", "חזקה", "אייתי", "חד", "סהדא", "דאכלה", "תלת", "שני", "סבור", "רבנן", "קמיה", "דאביי", "למימר", "היינו", "נסכא", "דרבי", "אבא"]
def paragraph8 : List String := ["דההוא", "גברא", "דחטף", "נסכא", "מחבריה", "אתא", "לקמיה", "דרבי", "אמי", "הוה", "יתיב", "ר'", "אבא", "קמיה", "אייתי", "חד", "סהדא", "דמיחטף", "חטפא", "מיניה", "אמר", "ליה", "אין", "חטפי", "ודידי", "חטפי", "אמר", "רבי", "אמי"]

def words : List String := paragraph7 ++ paragraph8
abbrev proves (witnesses years : Nat) : Bool := decide (witnesses ≥ 2) && decide (years ≥ 3)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 22).take 2 = ["דאביי", "למימר"]) else
  if p = «rabbi-abba» then decide ((words.drop 26).take 2 = ["דרבי", "אבא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 34).take 3 = ["לקמיה", "דרבי", "אמי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 13).take 6 = ["אייתי", "חד", "סהדא", "דאכלה", "תלת", "שני"]) ∧
    (proves 1 3 = false ∧ proves 2 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 42).take 6 = ["אייתי", "חד", "סהדא", "דמיחטף", "חטפא", "מיניה"]) ∧
    (proves 1 y = false) := by
  refine ⟨by decide, ?_⟩
  simp [proves]

end Talmud.OneWitnessForThreeYears
