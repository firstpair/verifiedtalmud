import VerifiedTalmud.Catalog
/-! 13a:4. The alternative account distinguishes a received teaching from a classroom argument. -/
namespace Talmud.TraditionAndExercise
open Catalog

def words : List String := ["ואיבעית", "אימא", "צד", "כרת", "נמי", "פריך", "ובן", "עזאי", "גמרא", "גמיר", "לה", "והא", "דקאמר", "רב", "הונא", "קל", "וחומר", "לא", "אמרה", "אלא", "לחדד", "בה", "תלמידיו:"]

def basis (p : Person) := if p = «shimon-b-azzai» then (words.drop 8).take 3 else
  if p = «rav-huna» then words.drop 15 else []
theorem methods : basis «shimon-b-azzai» = ["גמרא","גמיר","לה"] ∧
    (basis «rav-huna»).take 2 = ["קל","וחומר"] := by decide
theorem pupils : (basis «rav-huna»).drop 2 = ["לא","אמרה","אלא","לחדד","בה","תלמידיו:"] := by decide

end Talmud.TraditionAndExercise
