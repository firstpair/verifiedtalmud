import VerifiedTalmud.Catalog
/-! 69b:17–20. The first flag marks fourth-year fruit, the second that it is still in the owner’s possession. As with second tithe, the Torah leaves fourth-year fruit in the owner’s jurisdiction for desacralizing even though it is not his property; gleanings, his own property, can be renounced only while in his possession. Ravina says he would identify the pious ones with Rabbi Dosa, were it not that Rabbi Yoḥanan said the two said the same thing, which treats them as distinct. The flag marks Rabbi Yoḥanan’s statement. Plain Rabbi Dosa is the catalog entry rabbi-dosa; plain Ravina is taken as ravina-(i). -/
namespace Talmud.PiousOnesAndRabbiDosa
open Catalog

def paragraph17 : List String := ["מה", "קדש", "דכתיב", "גבי", "מעשר", "אע\"ג", "דממון", "גבוה", "הוא", "לענין", "פדייה", "אוקמיה", "רחמנא", "ברשותיה", "אף", "האי", "קדש", "נמי", "דכתיב", "גבי", "כרם", "רבעי", "אע\"ג", "דלאו", "ממון", "דידיה", "הוא", "לענין", "אחולי", "אוקמיה", "רחמנא", "ברשותיה"]
def paragraph18 : List String := ["דהא", "כי", "איתיה", "ברשותיה", "נמי", "הא", "לאו", "דידיה", "הוא", "והא", "מצי", "מחיל", "משום", "הכי", "מצי", "מחיל"]
def paragraph19 : List String := ["אבל", "גבי", "לקט", "כיון", "דממונא", "דידיה", "כי", "איתיה", "ברשותיה", "הוא", "דמצי", "מפקר", "ליה", "כי", "ליתיה", "ברשותיה", "לא", "מצי", "מפקר", "ליה"]
def paragraph20 : List String := ["אמר", "רבינא", "אי", "לאו", "דא\"ר", "יוחנן", "צנועין", "ורבי", "דוסא", "אמרו", "דבר", "אחד", "הוה", "אמינא", "מאן", "תנא", "צנועין", "רבי", "דוסא", "היא", "כי", "היכי", "דלא", "תקשי", "סתם", "משנה", "לרבי", "יוחנן", "ורבי", "יוחנן"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
abbrev canRelease (fourthYear inPossession : Bool) := fourthYear || inPossession
def piousTanna (yochananSaidSame : Bool) : Option Person := if yochananSaidSame then none else some «rabbi-dosa»

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 68).take 2 = ["אמר", "רבינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 72).take 2 = ["דא\"ר", "יוחנן"]) else
  if p = «rabbi-dosa» then decide ((words.drop 75).take 2 = ["ורבי", "דוסא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-dosa» = true ∧
     (words.drop 27).take 5 = ["לענין", "אחולי", "אוקמיה", "רחמנא", "ברשותיה"]) ∧
    (canRelease true p = true ∧ canRelease false false = false ∧ canRelease false true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-dosa» = true ∧
     (words.drop 80).take 8 = ["הוה", "אמינא", "מאן", "תנא", "צנועין", "רבי", "דוסא", "היא"]) ∧
    (piousTanna true = none ∧ piousTanna false = some «rabbi-dosa») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiousOnesAndRabbiDosa
