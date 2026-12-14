import VerifiedTalmud.Catalog
/-! 30a:14–16. The first flag marks one knife, the second two people slaughtering together. With two knives the concern is that each renders the animal a tereifa, not pressing. Rabbi Abba argues that with one knife the concern would be pressing. Rabbi Avin answers by amending the baraita’s wording; he is taken as rabbi-avin-(ravin). -/
namespace Talmud.OneKnifeTwoSlaughterers
open Catalog

def paragraph14 : List String := ["אמר", "ליה", "רבי", "אבא", "אי", "הכי", "היינו", "דתני", "עלה", "אין", "חוששין", "שמא", "יטרפו", "זה", "על", "זה", "אי", "אמרת", "בשלמא", "בשתי", "סכינין", "ושני", "בני", "אדם", "שפיר", "מהו", "דתימא", "ליחוש", "דלמא", "סמכי", "אהדדי", "והאי", "לא", "אתי", "למעבד", "רובא", "והאי", "לא", "אתי", "למעבד", "רובא", "קא", "משמע", "לן", "דאין", "חוששין"]
def paragraph15 : List String := ["אלא", "אי", "אמרת", "בסכין", "אחת", "ושני", "בני", "אדם", "האי", "אין", "חוששין", "שמא", "יטרפו", "זה", "על", "זה", "שמא", "ידרוסו", "זה", "על", "זה", "מיבעי", "ליה"]
def paragraph16 : List String := ["אמר", "ליה", "רבי", "אבין", "תני", "אין", "חוששין"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev saysPressing (oneKnife twoPeople : Bool) := oneKnife && twoPeople

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 2).take 2 = ["רבי", "אבא"]) else
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 71).take 2 = ["רבי", "אבין"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 9).take 7 = ["אין", "חוששין", "שמא", "יטרפו", "זה", "על", "זה"]) ∧
    (saysPressing false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 62).take 7 = ["שמא", "ידרוסו", "זה", "על", "זה", "מיבעי", "ליה"]) ∧
    (saysPressing true true = true ∧ saysPressing false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneKnifeTwoSlaughterers
