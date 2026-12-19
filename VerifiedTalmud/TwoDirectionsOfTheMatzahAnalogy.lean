import VerifiedTalmud.Catalog
/-! 43b:1. Test the proposed exclusion of women treating the first formulation as a one-way implication. A false antecedent leaves either status possible. A stronger reading would be required for exclusion. In Rabbi Eliezer’s reading on the next line the implication runs from avoiding leaven to eating matza. With women included in the prohibition, this forces the positive obligation. -/
namespace Talmud.TwoDirectionsOfTheMatzahAnalogy
open Catalog

def words : List String := ["סלקא", "דעתך", "אמינא", "הואיל", "וכתיב", "(דברים", "טז,", "ג)", "לא", "תאכל", "עליו", "חמץ", "שבעת", "ימים", "תאכל", "עליו", "מצות", "כל", "שישנו", "בקום", "אכול", "מצה", "ישנו", "בבל", "תאכל", "חמץ", "והני", "נשי", "הואיל", "וליתנהו", "בקום", "אכול", "מצה", "דהויא", "ליה", "מצות", "עשה", "שהזמן", "גרמא", "(היא)", "אימא", "בבל", "תאכל", "חמץ", "נמי", "ליתנהו", "קמ\"ל"]

def context43ap27 : List String := ["איצטריך"]
def context43ap25 : List String := ["התם", "נמי", "הכתיב", "כל", "ההוא", "מיבעי", "ליה", "לרבות", "את", "הנשים"]
def context43bp2 : List String := ["והשתא", "דאתרבו", "להו", "בבל", "תאכל", "חמץ", "איתרבי", "נמי", "לאכילת", "מצה", "כרבי", "אליעזר", "דאמר", "ר\"א", "נשים", "חייבות", "באכילת", "מצה", "דבר", "תורה", "שנא'", "לא", "תאכל", "עליו", "חמץ", "וגו'", "כל", "שישנו", "בבל", "תאכל", "חמץ", "ישנו", "באכילת", "מצה", "והני", "נשי", "נמי", "הואיל", "וישנן", "בבל", "תאכל", "חמץ", "ישנן", "בקום", "אכול", "מצה"]
abbrev forward (eat avoid : Bool) := eat = true → avoid = true
abbrev backward (eat avoid : Bool) := avoid = true → eat = true
def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context43bp2.drop 10).take 2 = ["כרבי", "אליעזר"]) else
  false

theorem textualCase  :
    ((words.drop 17).take 9 = ["כל", "שישנו", "בקום", "אכול", "מצה", "ישנו", "בבל", "תאכל", "חמץ"] ∧
     (words.drop 40).take 6 = ["אימא", "בבל", "תאכל", "חמץ", "נמי", "ליתנהו"]) ∧
    (((context43ap27.drop 0).take 1 = ["איצטריך"] ∧ (context43ap25.drop 7).take 3 = ["לרבות", "את", "הנשים"]) ∧ (forward false true ∧ forward false false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (eat : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 35).take 4 = ["מצות", "עשה", "שהזמן", "גרמא"] ∧
     (words.drop 46).take 1 = ["קמ\"ל"]) ∧
    (((context43ap27.drop 0).take 1 = ["איצטריך"] ∧ (context43ap25.drop 7).take 3 = ["לרבות", "את", "הנשים"] ∧ (context43bp2.drop 26).take 8 = ["כל", "שישנו", "בבל", "תאכל", "חמץ", "ישנו", "באכילת", "מצה"]) ∧ (backward eat true ↔ eat = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases eat <;> decide

end Talmud.TwoDirectionsOfTheMatzahAnalogy
