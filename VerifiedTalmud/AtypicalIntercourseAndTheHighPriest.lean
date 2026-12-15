import VerifiedTalmud.Catalog
/-! 59b:1–3. The flags mark atypical intercourse and following Rabbi Elazar’s view. The baraita follows Rabbi Meir, who permits such a woman to a High Priest; Rav follows Rabbi Elazar (a Tanna left unnamed: the plain name does not settle which Elazar). The flags mark intercourse with a man and intercourse not for marriage. Rav Yosef sets Rav’s case with an animal: she is a non-virgin but not a zona, since a zona requires a man. -/
namespace Talmud.AtypicalIntercourseAndTheHighPriest
open Catalog

def paragraph1 : List String := ["הא", "מני", "ר'", "מאיר", "היא", "ורב", "דאמר", "כר'", "אלעזר"]
def paragraph2 : List String := ["אי", "כרבי", "אלעזר", "מאי", "איריא", "משום", "בעולה", "תיפוק", "ליה", "דהויא", "לה", "זונה", "דהא", "א\"ר", "אלעזר", "פנוי", "הבא", "על", "הפנויה", "שלא", "לשם", "אישות", "עשאה", "זונה"]
def paragraph3 : List String := ["אמר", "רב", "יוסף", "כגון", "שנבעלה", "לבהמה", "דהתם", "משום", "בעולה", "איכא", "משום", "זונה", "ליכא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev barsHighPriest (atypical followsElazar : Bool) : Bool := atypical && followsElazar
abbrev zona (byMan notForMarriage : Bool) : Bool := byMan && notForMarriage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 1 = ["מאיר"]) else
  if p = «rav» then decide ((words.drop 5).take 1 = ["ורב"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 34).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 4 = ["מאיר", "היא", "ורב", "דאמר"]) ∧
    (barsHighPriest b false = false ∧ barsHighPriest true true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 39).take 7 = ["דהתם", "משום", "בעולה", "איכא", "משום", "זונה", "ליכא"]) ∧
    (zona false n = false ∧ zona true true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.AtypicalIntercourseAndTheHighPriest
