import VerifiedTalmud.Catalog
/-! 82b:4. Check the three paired positions in Rabbi Shimon ben Elazar’s illustration, with the occupation immediately following the animal in every case. The occupational examples form a consecutive six-word span before the contrast with human service. -/
namespace Talmud.ShimonThreeOccupations
open Catalog

def words : List String := ["ר\"ש", "בן", "אלעזר", "אומר", "אם", "ראית", "מימיך", "תניא", "ר\"ש", "בן", "אלעזר", "אומר", "מימי", "לא", "ראיתי", "צבי", "קייץ", "וארי", "סבל", "ושועל", "חנוני", "והם", "מתפרנסים", "שלא", "בצער", "והם", "לא", "נבראו", "אלא", "לשמשני", "ואני", "נבראתי", "לשמש", "את", "קוני", "מה", "אלו", "שלא", "נבראו", "אלא", "לשמשני", "מתפרנסים", "שלא", "בצער", "ואני", "שנבראתי", "לשמש", "את", "קוני", "אינו", "דין", "שאתפרנס", "שלא", "בצער", "אלא", "שהרעותי", "את", "מעשי", "וקיפחתי", "את", "פרנסתי", "שנאמר", "(ירמיהו", "ה,", "כה)", "עונותיכם", "הטו"]

def examples : List (Nat × Nat) := [(15, 16),(17, 18),(19, 20)]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 15).take 6 = ["צבי", "קייץ", "וארי", "סבל", "ושועל", "חנוני"]) ∧
    (examples.length = 3 ∧ examples.all (fun p => p.1 + 1 == p.2) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 21).take 4 = ["והם", "מתפרנסים", "שלא", "בצער"] ∧
     (words.drop 30).take 5 = ["ואני", "נבראתי", "לשמש", "את", "קוני"]) ∧
    (examples.map Prod.snd = [15+1, 15+3, 15+5] ∧ 20 < 30) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShimonThreeOccupations
