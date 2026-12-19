import VerifiedTalmud.Catalog
/-! 33a:1–2. Pure and impure together. Impure permitted for communal. -/
namespace Talmud.BlemishedFirstbornEaten
open Catalog

def paragraph1 : List String := ["ובית", "הלל", "הני", "מילי", "תם", "אבל", "בעל", "מום", "כתיב", "(דברים", "טו,", "כב)", "הטמא", "והטהור", "יחדיו", "יאכלנו", "ומה", "טמא", "שאינו", "אוכל", "בקדשים", "קלים", "אוכל", "בבכור", "זר", "שאוכל", "בקדשים", "קלים", "אינו", "דין", "שיאכל", "בבכור"]
def paragraph2 : List String := ["איכא", "למיפרך", "מה", "לטמא", "שכן", "הותר", "מכללו", "בעבודת", "צבור"]

def words : List String := paragraph1 ++ paragraph2
abbrev eat4289 : Bool := true

theorem textualCase  :
    ((words.drop 12).take 4 = ["הטמא", "והטהור", "יחדיו", "יאכלנו"]) ∧
    (eat4289 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 7 = ["מה", "לטמא", "שכן", "הותר", "מכללו", "בעבודת", "צבור"]) ∧
    (eat4289 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlemishedFirstbornEaten
