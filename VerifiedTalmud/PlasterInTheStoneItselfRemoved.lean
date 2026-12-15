import VerifiedTalmud.Catalog
/-! 47b:17–18. The first flag marks plaster set into the body of the stone, the second that the owner removed what he added. Rabbi Ami’s statement concerns annulment: once the addition is removed the stone is permitted. The flags are as before. One might have thought plaster in the stone itself forbids all of it; Rabbi Ami teaches that even then removing the addition permits it, and it stays forbidden only while the addition remains. -/
namespace Talmud.PlasterInTheStoneItselfRemoved
open Catalog

def paragraph17 : List String := ["אלא", "כי", "אתמר", "דרבי", "אמי", "לענין", "ביטול", "אתמר", "ואע\"ג", "דסייד", "וכייד", "בגופה", "של", "אבן", "כי", "נטל", "מה", "שחידש", "שפיר", "דמי"]
def paragraph18 : List String := ["דמהו", "דתימא", "כיון", "שסייד", "וכייד", "בגופה", "של", "אבן", "כאבן", "שחצבה", "מתחלה", "לעבודת", "כוכבים", "דמיא", "ותיתסר", "כולה", "קמ\"ל:"]

def words : List String := paragraph17 ++ paragraph18
abbrev stonePermitted (plasteredInBody removedAddition : Bool) : Bool := removedAddition

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 3).take 2 = ["דרבי", "אמי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 14).take 6 = ["כי", "נטל", "מה", "שחידש", "שפיר", "דמי"]) ∧
    (stonePermitted b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 28).take 8 = ["כאבן", "שחצבה", "מתחלה", "לעבודת", "כוכבים", "דמיא", "ותיתסר", "כולה"]) ∧
    (stonePermitted true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PlasterInTheStoneItselfRemoved
