import VerifiedTalmud.Catalog
/-! 72a:6. Rabbi Abba bar Kahana’s list follows the order of the biblical locations. The first three stand for Halah, Habor and the river Gozan. For the cities of Media each version names a different center with its surrounding towns. -/
namespace Talmud.TheTwoReadingsOfTheCitiesOfMedia
open Catalog

def words : List String := ["ופליגא", "דר'", "אבא", "בר", "כהנא", "דאמר", "ר'", "אבא", "בר", "כהנא", "מאי", "דכתיב", "(מלכים", "ב", "יח,", "יא)", "וינחם", "בחלח", "ובחבור", "נהר", "גוזן", "וערי", "מדי", "חלח", "זו", "חלזון", "חבור", "זו", "הדייב", "נהר", "גוזן", "זו", "גינזק", "ערי", "מדי", "זו", "חמדן", "וחברותיה", "ואמרי", "לה", "זו", "נהוונד", "וחברותיה"]

abbrev places678 (variant : Bool) := ["חלזון","הדייב","גינזק",if variant then "נהוונד" else "חמדן"]

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 1).take 4 = ["דר'", "אבא", "בר", "כהנא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rebbi-abba-b-kahana» = true ∧
     (words.drop 23).take 10 = ["חלח", "זו", "חלזון", "חבור", "זו", "הדייב", "נהר", "גוזן", "זו", "גינזק"]) ∧
    ((places678 v).take 3 = ["חלזון","הדייב","גינזק"]) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rebbi-abba-b-kahana» = true ∧
     (words.drop 33).take 10 = ["ערי", "מדי", "זו", "חמדן", "וחברותיה", "ואמרי", "לה", "זו", "נהוונד", "וחברותיה"]) ∧
    ((places678 false).getLast? = some "חמדן" ∧ (places678 true).getLast? = some "נהוונד") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoReadingsOfTheCitiesOfMedia
