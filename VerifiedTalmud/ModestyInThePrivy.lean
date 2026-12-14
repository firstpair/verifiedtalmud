import VerifiedTalmud.Catalog
/-! 62a:6–7. Snakes, scorpions and harmful spirits. Pairs were harmed there; they entered one at a time and kept the tradition of modesty and silence. -/
namespace Talmud.ModestyInThePrivy
open Catalog

def paragraph6 : List String := ["א\"ר", "תנחום", "בר", "חנילאי", "כל", "הצנוע", "בבית", "הכסא", "נצול", "משלשה", "דברים", "מן", "הנחשים", "ומן", "העקרבים", "ומן", "המזיקין", "ויש", "אומרים", "אף", "חלומותיו", "מיושבים", "עליו"]
def paragraph7 : List String := ["ההוא", "בית", "הכסא", "דהוה", "בטבריא", "כי", "הוו", "עיילי", "ביה", "בי", "תרי", "אפי'", "ביממא", "מתזקי", "רבי", "אמי", "ורבי", "אסי", "הוו", "עיילי", "ביה", "חד", "וחד", "לחודיה", "ולא", "מתזקי", "אמרי", "להו", "רבנן", "לא", "מסתפיתו", "אמרי", "להו", "אנן", "קבלה", "גמירינן", "קבלה", "דבית", "הכסא", "צניעותא", "ושתיקותא", "קבלה", "דיסורי", "שתיקותא", "ומבעי", "רחמי"]

def words : List String := paragraph6 ++ paragraph7
abbrev harmed (enteredTogether modestAndSilent : Bool) := enteredTogether && !modestAndSilent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tanchum-b-chanilai» then decide ((words.drop 1).take 3 = ["תנחום", "בר", "חנילאי"]) else
  if p = «rabbi-ammi» then decide ((words.drop 37).take 2 = ["רבי", "אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 39).take 2 = ["ורבי", "אסי"]) else
  false

theorem textualCase (snakes scorpions spirits : Nat) :
    (inPassage «rabbi-tanchum-b-chanilai» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 8).take 9 = ["נצול", "משלשה", "דברים", "מן", "הנחשים", "ומן", "העקרבים", "ומן", "המזיקין"]) ∧
    (snakes = 1 → scorpions = 1 → spirits = 1 → snakes + scorpions + spirits = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m t : Bool) :
    (inPassage «rabbi-tanchum-b-chanilai» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 44).take 5 = ["חד", "וחד", "לחודיה", "ולא", "מתזקי"]) ∧
    (harmed false m = false ∧ harmed t true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases t <;> decide

end Talmud.ModestyInThePrivy
