import VerifiedTalmud.Catalog
/-! 47a:7–8. From “between a man and his brother and his convert” Rabbi Yehuda learns that conversion must take place before a court. The first flag marks conversion before a court, the second acceptance of the commandments; without a court, he is not a convert. He had no witnesses but had sons. He is believed to disqualify himself but not his sons. The first flag marks a claim about himself, the second witnesses. -/
namespace Talmud.ConvertedBetweenHimselfAndHimself
open Catalog

def paragraph7 : List String := ["ת\"ר", "(דברים", "א,", "טז)", "ושפטתם", "צדק", "בין", "איש", "ובין", "אחיו", "ובין", "גרו", "מכאן", "א\"ר", "יהודה", "גר", "שנתגייר", "בב\"ד", "הרי", "זה", "גר", "בינו", "לבין", "עצמו", "אינו", "גר"]
def paragraph8 : List String := ["מעשה", "באחד", "שבא", "לפני", "רבי", "יהודה", "ואמר", "לו", "נתגיירתי", "ביני", "לבין", "עצמי", "א\"ל", "רבי", "יהודה", "יש", "לך", "עדים", "אמר", "ליה", "לאו", "יש", "לך", "בנים", "א\"ל", "הן", "א\"ל", "נאמן", "אתה", "לפסול", "את", "עצמך", "ואי", "אתה", "נאמן", "לפסול", "את", "בניך"]

def words : List String := paragraph7 ++ paragraph8
abbrev isConvert (beforeCourt accepted : Bool) : Bool := beforeCourt && accepted
abbrev believedAbout (himself hasWitnesses : Bool) : Bool := himself || hasWitnesses

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 29).take 3 = ["לפני", "רבי", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 5 = ["בינו", "לבין", "עצמו", "אינו", "גר"]) ∧
    (isConvert false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 53).take 11 = ["נאמן", "אתה", "לפסול", "את", "עצמך", "ואי", "אתה", "נאמן", "לפסול", "את", "בניך"]) ∧
    (believedAbout true false = true ∧ believedAbout false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvertedBetweenHimselfAndHimself
