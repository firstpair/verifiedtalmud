import VerifiedTalmud.Catalog
/-! 97a:2. Split at the comparison marker and compare the verbs following the repeated temporal connective. Check the singular form in the grape image and its plural counterpart with lips in the conclusion. -/
namespace Talmud.GrapesAndTheRepetitionOfATeaching
open Catalog

def words : List String := ["ככומר", "של", "ענבים", "מה", "כומר", "של", "ענבים", "כיון", "שמניח", "אדם", "אצבעו", "עליו", "מיד", "דובב", "אף", "תלמידי", "חכמים", "כיון", "שאומרים", "דבר", "שמועה", "מפיהם", "בעוה\"ז", "שפתותיהם", "דובבות", "בקבר:"]

abbrev trigger68 (p : List String) := (p.drop (p.idxOf "כיון" + 1)).head?
abbrev halves68 := words.splitOn "אף"

theorem textualCase  :
    ((words.drop 3).take 11 = ["מה", "כומר", "של", "ענבים", "כיון", "שמניח", "אדם", "אצבעו", "עליו", "מיד", "דובב"] ∧
     (words.drop 14).take 8 = ["אף", "תלמידי", "חכמים", "כיון", "שאומרים", "דבר", "שמועה", "מפיהם"]) ∧
    (halves68.length = 2 ∧ trigger68 halves68[0]! = some "שמניח" ∧ trigger68 halves68[1]! = some "שאומרים") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 2 = ["מיד", "דובב"] ∧
     (words.drop 23).take 3 = ["שפתותיהם", "דובבות", "בקבר:"]) ∧
    (halves68[0]!.getLast? = some "דובב" ∧ (halves68[1]!.reverse.take 3).reverse = ["שפתותיהם","דובבות","בקבר:"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GrapesAndTheRepetitionOfATeaching
