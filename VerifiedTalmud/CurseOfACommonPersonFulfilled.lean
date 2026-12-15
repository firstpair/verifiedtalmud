import VerifiedTalmud.Catalog
/-! 15a:18. Rabbi Elazar (rabbi-elazar-b-pedat) in the name of Rabbi Ḥanina (plain ר' חנינא, taken as rabbi-chanina-b-chama): Abimelech, an ordinary person, cursed Sarah with “a covering of the eyes”. Abimelech king of Gerar has no catalog entry and is modeled as a string. The model checks the curser and the target. It was fulfilled in her descendant: Isaac grew old and his eyes dimmed. -/
namespace Talmud.CurseOfACommonPersonFulfilled
open Catalog

def words : List String := ["ואמר", "רבי", "אלעזר", "אמר", "ר'", "חנינא", "אל", "תהי", "קללת", "הדיוט", "קלה", "בעיניך", "שהרי", "אבימלך", "קלל", "את", "שרה", "(בראשית", "כ,", "טז)", "הנה", "הוא", "לך", "כסות", "עינים", "ונתקיים", "בזרעה", "(בראשית", "כז,", "א)", "ויהי", "כי", "זקן", "יצחק", "ותכהין", "עיניו"]

abbrev cursed (curser : String) (target : Person) : Bool := curser == "Abimelech" && decide (target = «sarah»)
abbrev fulfilledIn (target : Person) : Person := if target = «sarah» then «isaac» else target

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 4).take 2 = ["ר'", "חנינא"]) else
  if p = «sarah» then decide ((words.drop 16).take 1 = ["שרה"]) else
  if p = «isaac» then decide ((words.drop 33).take 1 = ["יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «sarah» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 6).take 11 = ["אל", "תהי", "קללת", "הדיוט", "קלה", "בעיניך", "שהרי", "אבימלך", "קלל", "את", "שרה"]) ∧
    (cursed "Abimelech" «sarah» = true ∧ cursed "Abimelech" «isaac» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «sarah» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 30).take 6 = ["ויהי", "כי", "זקן", "יצחק", "ותכהין", "עיניו"]) ∧
    (fulfilledIn «sarah» = «isaac») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CurseOfACommonPersonFulfilled
