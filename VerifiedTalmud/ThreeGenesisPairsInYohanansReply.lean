import VerifiedTalmud.Catalog
/-! 38b:14. Check the order in Rabbi Yohanan’s presentation from plural invitation to singular narration, including the two possessive forms. The presentation puts each plural expression before its singular response even where the responding verse comes earlier in Genesis. -/
namespace Talmud.ThreeGenesisPairsInYohanansReply
open Catalog

def words : List String := ["א\"ר", "יוחנן", "כ\"מ", "שפקרו", "המינים", "תשובתן", "בצידן", "(בראשית", "א,", "כו)", "נעשה", "אדם", "בצלמנו", "(ואומר)", "(בראשית", "א,", "כז)", "ויברא", "אלהים", "את", "האדם", "בצלמו", "(בראשית", "יא,", "ז)", "הבה", "נרדה", "ונבלה", "שם", "שפתם", "(בראשית", "יא,", "ה)", "וירד", "ה'", "לראות", "את", "העיר", "ואת", "המגדל", "(בראשית", "לה,", "ז)", "כי", "שם", "נגלו", "אליו", "האלהים", "(בראשית", "לה,", "ג)", "לאל", "העונה", "אותי", "ביום", "צרתי"]

abbrev before64 (a b : String) := words.idxOf a < words.idxOf b ∧ words.idxOf b < words.length

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 3 = ["נעשה", "אדם", "בצלמנו"] ∧
     (words.drop 17).take 5 = ["ויברא", "אלהים", "את", "האדם", "בצלמו"]) ∧
    (before64 "נעשה" "ויברא" ∧ before64 "בצלמנו" "בצלמו") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 5 = ["הבה", "נרדה", "ונבלה", "שם", "שפתם"] ∧
     (words.drop 33).take 3 = ["וירד", "ה'", "לראות"] ∧
     (words.drop 43).take 5 = ["כי", "שם", "נגלו", "אליו", "האלהים"] ∧
     (words.drop 51).take 5 = ["לאל", "העונה", "אותי", "ביום", "צרתי"]) ∧
    (before64 "נרדה" "וירד" ∧ before64 "וירד" "נגלו" ∧ before64 "נגלו" "העונה" ∧ words.count "(בראשית" = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeGenesisPairsInYohanansReply
