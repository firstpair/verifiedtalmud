import VerifiedTalmud.Catalog
/-! 4a:13. One instance of the reported twenty-four. -/
namespace Talmud.PriestsCalledLevites
open Catalog

def words : List String := ["כהנים", "מנלן", "כדרבי", "יהושע", "בן", "לוי", "דאמר", "ר'", "יהושע", "בן", "לוי", "בעשרים", "וארבעה", "מקומות", "נקראו", "כהנים", "לוים", "וזה", "אחד", "מהן", "(יחזקאל", "מד,", "טו)", "והכהנים", "הלוים", "בני", "צדוק"]

def passage (a b : Person) := if (a,b) = («rabbi-yehoshua-b-levi»,«zadok-the-priest») then words.drop 23 else []
theorem exampleText : passage «rabbi-yehoshua-b-levi» «zadok-the-priest» = ["והכהנים","הלוים","בני","צדוק"] ∧
    (words.drop 11).take 3 = ["בעשרים","וארבעה","מקומות"] := by decide
theorem overlap : (words.drop 3).take 3 = (words.drop 8).take 3 ∧
    (passage «rabbi-yehoshua-b-levi» «zadok-the-priest»).drop 2 = ["בני","צדוק"] ∧
    (words.drop 17).take 3 = ["וזה","אחד","מהן"] := by decide

end Talmud.PriestsCalledLevites
