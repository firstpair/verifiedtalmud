import VerifiedTalmud.Catalog
/-! 110a:6. The first flag says money was very dear to him, the second that David saw it. David appointed him because he saw that he loved money. The first flag says he returned to God, the second that the man is Jonathan. His name was Jonathan; he is called Shebuel because he returned (שב) to God (אל) with all his heart. -/
namespace Talmud.ShebuelWhoReturnedToGod
open Catalog

def words : List String := ["כיון", "שראה", "דוד", "שממון", "חביב", "עליו", "ביותר", "מינהו", "על", "האוצרות", "שנאמר", "(דברי", "הימים", "א", "כו,", "כד)", "ושבואל", "בן", "גרשם", "בן", "מנשה", "נגיד", "על", "האוצרות", "וכי", "שבואל", "שמו", "והלא", "יהונתן", "שמו", "א\"ר", "יוחנן", "ששב", "לאל", "בכל", "לבו:"]

abbrev appointedOverTreasury (lovesMoney davidSaw : Bool) : Bool := lovesMoney && davidSaw
abbrev calledShebuel (returned isJonathan : Bool) : Bool := returned && isJonathan

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 1).take 2 = ["שראה", "דוד"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 2 = ["יוחנן", "ששב"]) else
  if p = «yehonatan-ben-gershom» then decide ((words.drop 28).take 2 = ["יהונתן", "שמו"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «king-david» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yehonatan-ben-gershom» = true ∧
     (words.drop 0).take 7 = ["כיון", "שראה", "דוד", "שממון", "חביב", "עליו", "ביותר"]) ∧
    (appointedOverTreasury true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (r : Bool) :
    (inPassage «king-david» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yehonatan-ben-gershom» = true ∧
     (words.drop 32).take 3 = ["ששב", "לאל", "בכל"]) ∧
    (calledShebuel r true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ShebuelWhoReturnedToGod
