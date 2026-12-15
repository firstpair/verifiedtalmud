import VerifiedTalmud.Catalog
/-! 28a:15–16. The first flag says the owner took the animal, the second that the priest performed the act; the name sanctifies with either. The first flag says the lot was drawn, the second that the goat was named; where the lot applies, as for the Yom Kippur goats, only the lot designates the sin offering. -/
namespace Talmud.NameAndLotForTheGoats
open Catalog

def paragraph15 : List String := ["אמר", "רב", "ה\"ק", "ומה", "במקום", "שלא", "קידש", "הגורל", "בלקיחת", "בעלים", "ובעשיית", "הכהן", "קידש", "השם", "אי", "בלקיחת", "בעלים", "אי", "בעשיית", "כהן", "כאן", "שיקדש", "הגורל", "שלא", "בלקיחה", "ושלא", "בעשייה", "אינו", "דין", "שיקדש", "השם", "אי", "בלקיחה", "אי", "בעשייה"]
def paragraph16 : List String := ["ת\"ל", "ועשהו", "חטאת", "הגורל", "עושהו", "חטאת", "ואין", "השם", "עושהו", "חטאת"]

def words : List String := paragraph15 ++ paragraph16
abbrev nameSanctifies (byOwner byPriest : Bool) : Bool := byOwner || byPriest
abbrev designated (lotDrawn named lotCase : Bool) : Bool := if lotCase then lotDrawn else named || lotDrawn
abbrev explains (p : Person) (byOwner byPriest : Bool) : Bool := decide (p = «rav») && nameSanctifies byOwner byPriest

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 12).take 8 = ["קידש", "השם", "אי", "בלקיחת", "בעלים", "אי", "בעשיית", "כהן"]) ∧
    (explains «rav» a b = true ↔ (a = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 41).take 4 = ["ואין", "השם", "עושהו", "חטאת"]) ∧
    (designated a b true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NameAndLotForTheGoats
