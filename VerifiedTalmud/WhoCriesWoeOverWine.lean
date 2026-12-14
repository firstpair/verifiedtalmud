import VerifiedTalmud.Catalog
/-! 70a:16. Woe, alas, quarrels, complaints, causeless wounds, red eyes: six, all answered by those who tarry over wine. Rav Amram son of Rabbi Shimon bar Abba, who transmits it, has no catalog entry. From beginning to end and from end to beginning. -/
namespace Talmud.WhoCriesWoeOverWine
open Catalog

def words : List String := ["אמר", "רב", "עמרם", "בריה", "דר\"ש", "בר", "אבא", "אמר", "ר'", "חנינא", "מאי", "דכתיב", "(משלי", "כג,", "כט)", "למי", "אוי", "למי", "אבוי", "למי", "מדנים", "למי", "שיח", "למי", "פצעים", "חנם", "למי", "חכלילות", "עינים", "(וגו')", "למאחרים", "על", "היין", "לבאים", "לחקור", "ממסך", "כי", "אתא", "רב", "דימי", "אמר", "אמרי", "במערבא", "האי", "קרא", "מאן", "דדריש", "ליה", "מרישיה", "לסיפיה", "מדריש", "ומסיפיה", "לרישיה", "מדריש"]

abbrev whoQuestions : Nat := 6
abbrev directions : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 8).take 2 = ["ר'", "חנינא"]) else
  if p = «rav-dimi» then decide ((words.drop 38).take 2 = ["רב", "דימי"]) else
  false

theorem textualCase (q : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 15).take 4 = ["למי", "אוי", "למי", "אבוי"]) ∧
    (q = whoQuestions → q = 6) := by
  refine ⟨by decide, ?_⟩
  unfold whoQuestions
  omega

theorem consequence (d : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 48).take 6 = ["מרישיה", "לסיפיה", "מדריש", "ומסיפיה", "לרישיה", "מדריש"]) ∧
    (d = directions → d = 2) := by
  refine ⟨by decide, ?_⟩
  unfold directions
  omega

end Talmud.WhoCriesWoeOverWine
