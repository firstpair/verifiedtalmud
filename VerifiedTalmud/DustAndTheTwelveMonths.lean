import VerifiedTalmud.Catalog
/-! 152b:12–13. The flags mark a righteous person and the hour before the resurrection. Rav Aḥai answers Rav Naḥman: only one hour before it. The flags mark death within twelve months and a soul stored beneath the Throne. Rabbi Abbahu answers the heretic that within twelve months the body remains and the soul rises and descends. -/
namespace Talmud.DustAndTheTwelveMonths
open Catalog

def paragraph12 : List String := ["א\"ל", "והכתיב", "(בראשית", "ג,", "יט)", "כי", "עפר", "אתה", "ואל", "עפר", "תשוב", "א\"ל", "ההוא", "שעה", "אחת", "קודם", "תחיית", "המתים"]
def paragraph13 : List String := ["א\"ל", "ההוא", "צדוקי", "לר'", "אבהו", "אמריתו", "נשמתן", "של", "צדיקים", "גנוזות", "תחת", "כסא", "הכבוד", "אובא", "טמיא", "היכא", "אסקיה", "לשמואל", "בנגידא", "א\"ל", "התם", "בתוך", "שנים", "עשר", "חדש", "הוה", "דתניא", "כל", "י\"ב", "חדש", "גופו", "קיים", "ונשמתו", "עולה", "ויורדת", "לאחר", "י\"ב", "חדש", "הגוף", "בטל"]

def words : List String := paragraph12 ++ paragraph13
abbrev toDust (righteous beforeResurrection : Bool) := !righteous || beforeResurrection
abbrev canBeRaised (withinTwelveMonths underThrone : Bool) := withinTwelveMonths || !underThrone

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 22).take 2 = ["אבהו", "אמריתו"]) else
  if p = «samuel-(prophet)» then decide ((words.drop 35).take 2 = ["לשמואל", "בנגידא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     (words.drop 12).take 6 = ["ההוא", "שעה", "אחת", "קודם", "תחיית", "המתים"]) ∧
    (toDust true false = false ∧ toDust true true = true ∧ toDust false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     (words.drop 48).take 5 = ["גופו", "קיים", "ונשמתו", "עולה", "ויורדת"]) ∧
    (canBeRaised true u = true ∧ canBeRaised false true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.DustAndTheTwelveMonths
