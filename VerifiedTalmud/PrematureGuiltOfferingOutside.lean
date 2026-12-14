import VerifiedTalmud.Catalog
/-! 114b:11–13. Only when he slaughtered it for its own sake; not for its sake he is liable, since then it would be fit inside. The first flag is slaughter for its own sake; the second that its designation was uprooted. The Sage who says this, Rabbi Ḥilkiya of the house of Rav Tovi, is left unnamed because the text’s reading of his name is uncertain. To be fit inside it needs its designation uprooted; slaughtered for its own sake, it was not uprooted. Rav Huna then objects to the whole claim. -/
namespace Talmud.PrematureGuiltOfferingOutside
open Catalog

def paragraph11 : List String := ["א\"ר", "חלקיה", "(דבי)", "רב", "טובי", "לא", "שנו", "אלא", "לשמו", "אבל", "שלא", "לשמו", "חייב", "הואיל", "וראוי", "לשלא", "לשמו", "בפנים"]
def paragraph12 : List String := ["אי", "הכי", "לשמו", "נמי", "ניחייב", "הואיל", "וראוי", "לשלא", "לשמו", "בפנים", "בעי", "עקירה"]
def paragraph13 : List String := ["מתקיף", "לה", "רב", "הונא", "וכי", "יש", "לך", "דבר", "שאינו", "כשר", "לשמו", "וכשר", "שלא", "לשמו", "ולא", "והרי"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev liableOutside (forItsSake uprooted : Bool) := !forItsSake || uprooted

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 30).take 4 = ["מתקיף", "לה", "רב", "הונא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 5).take 8 = ["לא", "שנו", "אלא", "לשמו", "אבל", "שלא", "לשמו", "חייב"]) ∧
    (liableOutside false u = true ∧ liableOutside true false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 28).take 2 = ["בעי", "עקירה"]) ∧
    (liableOutside true u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.PrematureGuiltOfferingOutside
