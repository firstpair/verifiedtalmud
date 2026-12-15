import VerifiedTalmud.Catalog
/-! 28a:11–14. For the Yom Kippur goats compare the verse’s lot requirement with the proposal that speech could independently designate. Test the baraita’s conclusion for the goats alone. Its application to the timing of other designations is raised as an objection. -/
namespace Talmud.LotsAndSpeechOnTheTwoGoats
open Catalog

def paragraph11 : List String := ["מיתיבי", "(ויקרא", "טז,", "ט)", "ועשהו", "חטאת", "הגורל", "עושהו", "חטאת", "ואין", "השם", "עושהו", "חטאת", "ואין", "כהן", "עושה", "חטאת"]
def paragraph12 : List String := ["שיכול", "והלא", "דין", "הוא", "ומה", "במקום", "שלא", "קידש", "הגורל", "קידש", "השם", "מקום", "שיקדש", "הגורל", "אינו", "דין", "שיקדש", "השם"]
def paragraph13 : List String := ["ת\"ל", "ועשהו", "חטאת", "הגורל", "עושהו", "חטאת", "ואין", "השם", "עושהו", "חטאת"]
def paragraph14 : List String := ["קתני", "שם", "דומיא", "דגורל", "מה", "גורל", "לאו", "בלקיחה", "ולאו", "בעשייה", "אף", "השם", "נמי", "לאו", "בלקיחה", "ולאו", "בעשייה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev designated (extend lots speech : Bool) := lots || (extend && speech)

theorem textualCase (l s : Bool) :
    ((words.drop 6).take 7 = ["הגורל", "עושהו", "חטאת", "ואין", "השם", "עושהו", "חטאת"] ∧
     (words.drop 28).take 7 = ["מקום", "שיקדש", "הגורל", "אינו", "דין", "שיקדש", "השם"]) ∧
    (designated true l s ≠ designated false l s ↔ l = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (l : Bool) :
    ((words.drop 38).take 7 = ["הגורל", "עושהו", "חטאת", "ואין", "השם", "עושהו", "חטאת"]) ∧
    (designated false l true = designated false l false ∧ designated false l false = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LotsAndSpeechOnTheTwoGoats
