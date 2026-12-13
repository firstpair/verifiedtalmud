import VerifiedTalmud.Catalog
/-! 138a:10. Compare the two sides of Rabbi Zeira’s analogy. -/
namespace Talmud.SiftingPositions
open Catalog

def words : List String := ["אמר", "ר'", "זירא", "כוותי", "דידי", "מסתברא", "מה", "דרכו", "של", "מרקד", "פסולת", "מלמעלה", "ואוכל", "מלמטה", "אף", "הכא", "נמי", "פסולת", "מלמעלה", "ואוכל", "מלמטה"]

def layout (p : Person) (wine : Bool) :=
  if p = «rav-zera» then (words.drop (if wine then 17 else 10)).take 4 else []
theorem parallel : layout «rav-zera» true = layout «rav-zera» false ∧
    (words.drop 14).take 3 = ["אף","הכא","נמי"] := by decide
theorem layers (wine : Bool) : (layout «rav-zera» wine).take 2 = ["פסולת","מלמעלה"] ∧
    (layout «rav-zera» wine).drop 2 = ["ואוכל","מלמטה"] := by cases wine <;> decide

end Talmud.SiftingPositions
