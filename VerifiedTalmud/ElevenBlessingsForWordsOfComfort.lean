import VerifiedTalmud.Catalog
/-! 9b:9. Compare the stated eleven with the six for giving a coin in paragraph eight. These are separate reported counts, with no assumption of additivity. Use the total given by the teaching introducing Isaiah. The abbreviated citation does not enumerate all eleven individually. -/
namespace Talmud.ElevenBlessingsForWordsOfComfort
open Catalog

def words : List String := ["והמפייסו", "בדברים", "מתברך", "באחת", "עשרה", "ברכות", "שנאמר", "(ישעיהו", "נח,", "י)", "ותפק", "לרעב", "נפשך", "ונפש", "נענה", "תשביע", "וזרח", "בחשך", "אורך", "ואפלתך", "כצהרים", "ונחך", "ה'", "תמיד", "והשביע", "בצחצחות", "נפשך", "וגו'", "ובנו", "ממך", "חרבות", "עולם", "מוסדי", "דור", "ודור", "תקומם", "וגו'"]

abbrev comfort475 := 11
abbrev gift475 := 6

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 7).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «isaiah» = true ∧
     (words.drop 0).take 6 = ["והמפייסו", "בדברים", "מתברך", "באחת", "עשרה", "ברכות"]) ∧
    (comfort475 = gift475 + 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «isaiah» = true ∧
     (words.drop 10).take 6 = ["ותפק", "לרעב", "נפשך", "ונפש", "נענה", "תשביע"]) ∧
    (gift475 + n ≥ comfort475 ↔ 5 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold gift475 comfort475
  omega

end Talmud.ElevenBlessingsForWordsOfComfort
