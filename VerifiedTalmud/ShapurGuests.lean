import VerifiedTalmud.Catalog
/-! 76b:3. Distinguish the order of introduction from the order of the gifts. -/
namespace Talmud.ShapurGuests
open Catalog

def words : List String := ["כי", "הא", "דמר", "יהודה", "ובאטי", "בר", "טובי", "הוו", "יתבי", "קמיה", "דשבור", "מלכא", "אייתו", "לקמייהו", "אתרוגא", "פסק", "אכל", "פסק", "והב", "ליה", "לבאטי", "בר", "טובי", "הדר", "דצה", "עשרה", "זימני", "בארעא", "פסק", "הב", "ליה", "למר", "יהודה", "א\"ל", "באטי", "בר", "טובי", "וההוא", "גברא", "לאו", "בר", "ישראל", "הוא", "א\"ל", "מר", "קים", "לי", "בגויה", "ומר", "לא", "קים", "לי", "בגויה"]

def introduced (p : Person) := if p = «king-shapur» then [words[3]!,words[6]!] else []
def served (p : Person) := if p = «king-shapur» then [words[22]!,words[32]!] else []
theorem guests : introduced «king-shapur» = ["יהודה","טובי"] ∧ served «king-shapur» = ["טובי","יהודה"] ∧
    (words.drop 10).take 2 = ["דשבור","מלכא"] := by decide
theorem reversal : served «king-shapur» = (introduced «king-shapur»).reverse ∧ served «king-shapur» ≠ introduced «king-shapur» ∧
    (served «king-shapur»).Nodup := by decide
theorem answer : (words.drop 45).take 3 = words.drop 50 ∧ words[49]? = some "לא" ∧
    (served «king-shapur»).head? = some "טובי" := by decide

end Talmud.ShapurGuests
