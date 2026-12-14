import VerifiedTalmud.Catalog
/-! 50a:8–9. Rank the sela as 1, the litra as 2 and the kintar as 3, and number Torah, Prophets and Writings the same way. Efron’s silver is the exception. The second flag marks the verse they found that permits it. -/
namespace Talmud.SilverOfScripture
open Catalog

def paragraph8 : List String := ["אמר", "רבי", "חנינא", "כל", "כסף", "האמור", "בתורה", "סתם", "סלע", "דנביאים", "ליטרין", "דכתובין", "קינטרין", "חוץ", "מן", "כספו", "של", "עפרון", "שאע\"פ", "שכתוב", "בתורה", "סתם", "קינטרין", "דכתיב", "(בראשית", "כג,", "טז)", "ארבע", "מאות", "שקל", "כסף", "עובר", "לסוחר", "ואיכא", "דוכתא", "דקא", "קרו", "לקינטרא", "תיקלא"]
def paragraph9 : List String := ["א\"ר", "אושעיא", "ביקשו", "לגנוז", "כל", "כסף", "וזהב", "שבעולם", "מפני", "כספה", "וזהבה", "של", "ירושלים", "עד", "שמצאו", "לו", "מקרא", "מן", "התורה", "שהוא", "מותר", "שנאמר", "(יחזקאל", "ז,", "כב)", "ובאו", "בה", "פריצים", "וחללוה"]

def words : List String := paragraph8 ++ paragraph9
abbrev unitRank (part : Nat) (efron : Bool) : Nat := if efron then 3 else part
abbrev hidden (sought verseFound : Bool) := sought && !verseFound

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "חנינא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 40).take 2 = ["אושעיא", "ביקשו"]) else
  if p = «efron» then decide ((words.drop 17).take 1 = ["עפרון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «efron» = true ∧
     (words.drop 3).take 6 = ["כל", "כסף", "האמור", "בתורה", "סתם", "סלע"]) ∧
    (unitRank 1 false = 1 ∧ unitRank 2 false = 2 ∧ unitRank 3 false = 3 ∧ unitRank 1 true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «efron» = true ∧
     (words.drop 41).take 6 = ["ביקשו", "לגנוז", "כל", "כסף", "וזהב", "שבעולם"]) ∧
    (hidden true v = false ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SilverOfScripture
