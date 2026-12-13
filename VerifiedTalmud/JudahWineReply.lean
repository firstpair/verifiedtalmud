import VerifiedTalmud.Catalog
/-! 49b:9. Rabbi Yehuda’s reply to the matron. -/
namespace Talmud.JudahWineReply
open Catalog

def words : List String := ["אמרה", "ההיא", "מטרוניתא", "לרבי", "יהודה", "מורה", "ורוי", "אמר", "לה", "הימנותא", "בידא", "דההיא", "איתתא", "אי", "טעימנא", "אלא", "קידושא", "ואבדלתא", "וארבעה", "כסי", "דפסחא", "וחוגרני", "צידעי", "מן", "הפסח", "עד", "העצרת", "אלא", "(קהלת", "ח,", "א)", "חכמת", "אדם", "תאיר", "פניו"]

def occasions (p : Person) := if p = «rabbi-yehudah-b-ilai» then [words[16]!,words[17]!,words[20]!] else []
theorem listOfThree : occasions «rabbi-yehudah-b-ilai» = ["קידושא","ואבדלתא","דפסחא"] ∧
    (words.drop 18).take 2 = ["וארבעה","כסי"] := by decide
theorem festivals : (words.drop 23).take 4 = ["מן","הפסח","עד","העצרת"] ∧
    words.drop 31 = ["חכמת","אדם","תאיר","פניו"] ∧ (occasions «rabbi-yehudah-b-ilai»).length = 3 := by decide

end Talmud.JudahWineReply
