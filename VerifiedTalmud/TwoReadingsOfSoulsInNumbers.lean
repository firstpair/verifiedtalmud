import VerifiedTalmud.Catalog
/-! 52a:12–14. Record the first interpretation of the verse about Korah’s assembly as identifying what was affected. The alternate interpretation asks about motive and associates the flattery with food. Keep the interpretive roles distinct. -/
namespace Talmud.TwoReadingsOfSoulsInNumbers
open Catalog

def paragraph12 : List String := ["מאן", "דיליף", "מעדת", "קרח", "מנא", "ליה", "דכתיב", "(במדבר", "יז,", "ג)", "ואת", "מחתות", "החטאים", "האלה", "בנפשותם", "שנשמתן", "נשרפת", "וגוף", "קיים"]
def paragraph13 : List String := ["ואידך", "ההיא", "שריפה", "ממש", "היא", "ומאי", "בנפשותם", "שנתחייבו", "שריפה", "על", "עסקי", "נפשותם"]
def paragraph14 : List String := ["כדריש", "לקיש", "דאמר", "ריש", "לקיש", "מאי", "דכתיב", "(תהלים", "לה,", "טז)", "בחנפי", "לעגי", "מעוג", "חרק", "עלי", "שנימו", "בשביל", "חנופה", "שהחניפו", "לקרח", "על", "עסקי", "לגימה", "חרק", "עליהן", "שר", "של", "גיהנם", "שניו"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev soulReadings := [("what was affected", "body intact"), ("motive", "sustenance")]

def inPassage (p : Person) : Bool :=
  if p = «korach» then decide ((words.drop 3).take 1 = ["קרח"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 34).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «korach» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 2 = ["מעדת", "קרח"] ∧
     (words.drop 14).take 5 = ["בנפשותם", "שנשמתן", "נשרפת", "וגוף", "קיים"]) ∧
    (soulReadings.lookup "what was affected" = some "body intact") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «korach» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 28).take 3 = ["על", "עסקי", "נפשותם"] ∧
     (words.drop 33).take 3 = ["דאמר", "ריש", "לקיש"] ∧
     (words.drop 49).take 5 = ["שהחניפו", "לקרח", "על", "עסקי", "לגימה"]) ∧
    (soulReadings.lookup "motive" = some "sustenance" ∧ soulReadings.lookup "motive" ≠ soulReadings.lookup "what was affected") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsOfSoulsInNumbers
