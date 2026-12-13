import VerifiedTalmud.Catalog
/-! 32a:9. Count the exact word with its preposition. The opening description and Yehuda’s gloss both use it. The quotation between them has a different prefix. The final two words of the three-word quotation recur unchanged in the gloss. The first word alone differs by the prefixed conjunction. -/
namespace Talmud.YohananAndTheHouseInTheWall
open Catalog

def words : List String := ["בית", "הבנוי", "בחומה", "ר'", "יהודה", "אומר", "אינו", "כבתי", "ערי", "חומה", "[וכו']:", "אמר", "רבי", "יוחנן", "ושניהם", "מקרא", "אחד", "דרשו", "(יהושע", "ב,", "טו)", "ותורידם", "בחבל", "בעד", "החלון", "כי", "ביתה", "בקיר", "החומה", "ובחומה", "היא", "יושבת", "(ר\"מ)", "[ר'", "שמעון]", "סבר", "כפשטיה", "דקרא", "ור'", "יהודה", "סבר", "בחומה", "היא", "יושבת", "ולא", "בעיר", "חומה:"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 2).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 1 = ["יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["בית", "הבנוי", "בחומה"] ∧
     (words.drop 14).take 4 = ["ושניהם", "מקרא", "אחד", "דרשו"] ∧
     (words.drop 25).take 4 = ["כי", "ביתה", "בקיר", "החומה"]) ∧
    (hits = [0 + 2, 41]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 3 = ["ובחומה", "היא", "יושבת"] ∧
     (words.drop 41).take 6 = ["בחומה", "היא", "יושבת", "ולא", "בעיר", "חומה:"]) ∧
    (let x := (words.drop 29).take 3; let y := ((words.drop 41).take 4).take 3; x.tail = y.tail ∧ x.head? ≠ y.head?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananAndTheHouseInTheWall
