import VerifiedTalmud.Catalog
/-! 118b:16–18. The first flag marks the quarrel, the second that she prefers being married; Reish Lakish’s proverb “better to sit as two than to sit as a widow” establishes the second, so it is no benefit. Reish Lakish, Abaye, Rav Pappa and Rav Ashi each give one: four in all. -/
namespace Talmud.TanDuRatherThanWidowhood
open Catalog

def paragraph16 : List String := ["אמר", "ליה", "רבינא", "לרבא", "המזכה", "גט", "לאשתו", "במקום", "קטטה", "מהו", "כיון", "דאית", "לה", "קטטה", "בהדיה", "זכות", "הוא", "לה", "או", "דלמא", "ניחא", "דגופא", "עדיף", "לה", "תא", "שמע", "דאמר", "ריש", "לקיש", "טב", "למיתב", "טן", "דו", "מלמיתב", "ארמלו"]
def paragraph17 : List String := ["אביי", "אמר", "דשומשמנא", "גברא", "כורסיה", "בי", "חרתא", "רמו", "לה", "רב", "פפא", "אמר", "דנפצא", "גברא", "תיקרי", "בסיפי", "בבא", "ותיתיב"]
def paragraph18 : List String := ["רב", "אשי", "אומר", "דקולסא", "גברא", "לא", "בעיא", "טלפחי", "לקידרא", "תנא", "וכולן", "מזנות", "ותולות", "בבעליהן:"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev divorceIsBenefit (quarrel prefersMarriage : Bool) := quarrel && !prefersMarriage
abbrev proverbs (reishLakish abaye pappa ashi : Nat) := reishLakish + abaye + pappa + ashi

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 3 = ["אמר", "ליה", "רבינא"]) else
  if p = «rava» then decide ((words.drop 3).take 1 = ["לרבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 26).take 3 = ["דאמר", "ריש", "לקיש"]) else
  if p = «abaye» then decide ((words.drop 35).take 2 = ["אביי", "אמר"]) else
  if p = «rav-pappa» then decide ((words.drop 44).take 3 = ["רב", "פפא", "אמר"]) else
  if p = «rav-ashi» then decide ((words.drop 53).take 3 = ["רב", "אשי", "אומר"]) else
  false

theorem textualCase (q : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 29).take 6 = ["טב", "למיתב", "טן", "דו", "מלמיתב", "ארמלו"]) ∧
    (divorceIsBenefit q true = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (a b c d : Nat) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 56).take 6 = ["דקולסא", "גברא", "לא", "בעיא", "טלפחי", "לקידרא"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → proverbs a b c d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold proverbs
  omega

end Talmud.TanDuRatherThanWidowhood
