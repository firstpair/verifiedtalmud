import VerifiedTalmud.Catalog
/-! 26b:3–6. Words 0 to 2 are ḥaloglogot, salseleha and the broom of Isaiah, each learned from the maidservant (source 0) of Rabbi Yehuda HaNasi’s house. Word 3, yehav, was learned from an Arab traveller (source 1) who told Rabba bar bar Ḥana to put his load on the camel. -/
namespace Talmud.WordsLearnedFromTheMaidservant
open Catalog

def paragraph3 : List String := ["לא", "הוו", "ידעי", "רבנן", "מאי", "חלוגלוגות", "יומא", "חד", "שמעוה", "לאמתא", "דבי", "רבי", "דחזית", "לההוא", "גברא", "דקא", "מבדר", "פרפחיניה", "אמרה", "ליה", "עד", "מתי", "אתה", "מפזר", "חלוגלוגך"]
def paragraph4 : List String := ["לא", "הוו", "ידעי", "רבנן", "מאי", "(משלי", "ד,", "ח)", "סלסלה", "ותרוממך", "יומא", "חד", "שמעוה", "לאמתא", "דבי", "רבי", "דהוות", "אמרה", "לההוא", "גברא", "דהוה", "קא", "מהפך", "בשעריה", "אמרה", "ליה", "עד", "מתי", "אתה", "מסלסל", "בשערך"]
def paragraph5 : List String := ["לא", "הוו", "ידעי", "רבנן", "מאי", "(ישעיהו", "יד,", "כג)", "וטאטאתיה", "במטאטא", "השמד", "יומא", "חד", "שמעוה", "לאמתא", "דבי", "רבי", "דהוות", "אמרה", "לחבירתה", "שקולי", "טאטיתא", "וטאטי", "ביתא"]
def paragraph6 : List String := ["לא", "הוו", "ידעי", "רבנן", "מאי", "(תהלים", "נה,", "כג)", "השלך", "על", "ה'", "יהבך", "והוא", "יכלכלך", "אמר", "רבה", "בר", "בר", "חנה", "יומא", "חד", "הוה", "אזלינא", "בהדי", "ההוא", "טייעא", "הוה", "דרינא", "טונא", "ואמר", "לי", "שקול", "יהביך", "ושדי", "אגמלאי:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev source (word : Nat) : Nat := if word < 3 then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 10).take 2 = ["דבי", "רבי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 95).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 54).take 2 = ["מסלסל", "בשערך"]) ∧
    (source 0 = 0 ∧ source 1 = 0 ∧ source 2 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 111).take 3 = ["שקול", "יהביך", "ושדי"]) ∧
    (source 3 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WordsLearnedFromTheMaidservant
