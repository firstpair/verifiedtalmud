import VerifiedTalmud.Catalog
/-! 5a:5–6. Each of the seven brings a bull, and each remaining tribe of the twelve brings one on their account. Seven tribes bring seven bulls and the court one more. The tanna of this view is named only by an abbreviation. -/
namespace Talmud.BullsOfSinningTribes
open Catalog

def paragraph5 : List String := ["אשר", "חטאו", "חטאו", "שני", "שבטים", "מביאין", "שני", "פרים", "חטאו", "שלשה", "מביאין", "שלשה", "או", "אינו", "אומר", "אלא", "חטאו", "שני", "יחידים", "מביאין", "שני", "פרים", "חטאו", "ג'", "מביאין", "ג'", "ת\"ל", "הקהל", "הקהל", "חייב", "וכל", "קהל", "וקהל", "חייב", "כיצד", "חטאו", "שני", "שבטים", "מביאין", "שני", "פרים", "חטאו", "ז'", "מביאין", "ז'", "ושאר", "שבטים", "שלא", "חטאו", "מביאין", "על", "ידיהן", "פר", "פר", "שאפילו", "אלו", "שלא", "חטאו", "מביאין", "ע\"י", "החוטאין", "לכך", "נאמר", "קהל", "לחייב", "על", "כל", "קהל", "וקהל", "דברי", "רבי", "יהודה"]
def paragraph6 : List String := ["ר\"ש", "אומר", "ז'", "שבטים", "שחטאו", "מביאין", "ז'", "פרים", "ובית", "דין", "מביאין", "על", "ידיהן", "פר", "שנאמר", "למטה", "קהל", "ונאמר", "למעלה", "קהל", "מה", "קהל", "האמור", "למעלה", "ב\"ד", "עם", "הקהל", "אף", "קהל", "האמור", "למטה", "ב\"ד", "עם", "הקהל"]

def words : List String := paragraph5 ++ paragraph6


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 69).take 3 = ["דברי", "רבי", "יהודה"]) else
  false

theorem textualCase (s r : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 45).take 9 = ["ושאר", "שבטים", "שלא", "חטאו", "מביאין", "על", "ידיהן", "פר", "פר"]) ∧
    (s = 7 → r = 12 - s → r = 5 ∧ s + r = 12) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s c : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 80).take 6 = ["ובית", "דין", "מביאין", "על", "ידיהן", "פר"]) ∧
    (s = 7 → c = 1 → s + c = 8 ∧ s + c < 12) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BullsOfSinningTribes
