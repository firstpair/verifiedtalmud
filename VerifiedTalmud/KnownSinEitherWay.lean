import VerifiedTalmud.Catalog
/-! 5a:9–11. The flags record that the food was forbidden fat or leftover sacrificial meat. Rabbi Eliezer’s argument needs no knowledge of which. Rav Ashi limits the argument by a verse. This theorem records only the case that the argument itself does not reach. -/
namespace Talmud.KnownSinEitherWay
open Catalog

def paragraph9 : List String := ["אמר", "מר", "ונודעה", "החטאת", "ולא", "שיודעו", "החוטאין", "מאן", "תנא", "אמר", "רב", "יהודה", "אמר", "רב", "ואיתימא", "רבא", "דלא", "כרבי", "אליעזר", "דתנן"]
def paragraph10 : List String := ["אמר", "ר'", "אליעזר", "מה", "נפשך", "אם", "חלב", "אכל", "חייב", "נותר", "אכל", "חייב"]
def paragraph11 : List String := ["רב", "אשי", "אמר", "אפילו", "תימא", "רבי", "אליעזר", "שאני", "הכא", "דכתיב", "אשר", "חטאו", "עליה", "התם", "נמי", "הכתי'", "אשר", "חטא", "בה", "ההוא", "מיבעי", "ליה", "פרט", "למתעסק"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev liable (fat leftover : Bool) := fat || leftover

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 9).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-ashi» then decide ((words.drop 33).take 1 = ["אשי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 18).take 1 = ["אליעזר"]) else
  false

theorem textualCase (f n : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 7 = ["אם", "חלב", "אכל", "חייב", "נותר", "אכל", "חייב"]) ∧
    ((f != n) = true → liable f n = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases n <;> decide

theorem consequence (f n : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 35).take 6 = ["אפילו", "תימא", "רבי", "אליעזר", "שאני", "הכא"]) ∧
    (liable f n = false ↔ f = false ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases n <;> decide

end Talmud.KnownSinEitherWay
