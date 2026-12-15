import VerifiedTalmud.Catalog
/-! 107b:17–18. The first flag marks an obstruction, the second that it comes from the man. Rabbi Eliezer ben Yaakov says an obstruction from the man leaves her as his wife and one not from him as if she were not; the case without obstruction is modeled as plain marriage. He is not named, since the catalog cannot yet tell the two Tannaim of that name apart. Rav Yehuda (or a baraita) reports that at first the bill of refusal said: I do not desire him, I do not want him, and I do not wish to be married to him; the formula was then shortened because it was too long. -/
namespace Talmud.ObstacleFromTheHusband
open Catalog

def paragraph17 : List String := ["רבי", "אליעזר", "בן", "יעקב", "אומר", "כל", "עכבה", "שהיא", "מן", "האיש", "כאילו", "היא", "אשתו", "כל", "עכבה", "שאינה", "מן", "האיש", "כאילו", "אינה", "אשתו:"]
def paragraph18 : List String := ["גמ׳", "אמר", "רב", "יהודה", "ואמרי", "לה", "במתניתא", "תנא", "בראשונה", "היו", "כותבין", "גט", "מיאון", "לא", "רעינא", "ביה", "ולא", "צבינא", "ביה", "ולית", "אנא", "בעיא", "להתנסבא", "ליה", "כיון", "דחזו", "דנפיש", "דיבורא", "אמרי"]

def words : List String := paragraph17 ++ paragraph18
abbrev asHisWife (obstacle fromMan : Bool) : Bool := if obstacle then fromMan else true
abbrev firstRefusalFormula : List String := ["לא רעינא ביה", "לא צבינא ביה", "לית אנא בעיא להתנסבא ליה"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 22).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 8 = ["כל", "עכבה", "שהיא", "מן", "האיש", "כאילו", "היא", "אשתו"]) ∧
    (asHisWife true true = true ∧ asHisWife true false = false ∧ asHisWife false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 34).take 6 = ["לא", "רעינא", "ביה", "ולא", "צבינא", "ביה"]) ∧
    (firstRefusalFormula.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ObstacleFromTheHusband
