import VerifiedTalmud.Catalog
/-! 145a:11–12. He holds betrothal money is given to sink, so it is never returned whatever the second flag. Rabbi Yehuda says it is not given to sink, and Rabbi Yosei is unsure. He pays half of each disputed amount: betrothed with twenty, thirty halves; with thirty, twenty halves. -/
namespace Talmud.BetrothalMoneyGivenToSink
open Catalog

def paragraph11 : List String := ["ואלא", "באשת", "כהן", "שנאנסה", "ובקדושין", "לטיבועין", "ניתנו", "קמיפלגי", "רבי", "מאיר", "סבר", "קדושין", "לטיבועין", "ניתנו", "ור'", "יהודה", "סבר", "לאו", "לטיבועין", "ניתנו", "ורבי", "יוסי", "מספקא", "ליה", "אי", "לטיבועין", "ניתנו", "אי", "לא"]
def paragraph12 : List String := ["והלכך", "קדשה", "בעשרים", "נותן", "לה", "שלשים", "חצאין", "קדשה", "בשלשים", "נותן", "לה", "עשרים", "חצאין"]

def words : List String := paragraph11 ++ paragraph12
abbrev returned (givenToSink sheIsForbidden : Bool) := !givenToSink && sheIsForbidden
abbrev halves (betrothalSum : Nat) : Nat := 50 - betrothalSum

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 8).take 3 = ["רבי", "מאיר", "סבר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 3 = ["ור'", "יהודה", "סבר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 20).take 3 = ["ורבי", "יוסי", "מספקא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 6 = ["רבי", "מאיר", "סבר", "קדושין", "לטיבועין", "ניתנו"]) ∧
    (returned true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 30).take 6 = ["קדשה", "בעשרים", "נותן", "לה", "שלשים", "חצאין"]) ∧
    (halves 20 = 30 ∧ halves 30 = 20) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothalMoneyGivenToSink
