import VerifiedTalmud.Catalog
/-! 3b:9. The flags mark that clouds and winds come and that they come after rainfall. Ulla (some say Rav Yehuda) limits the baraita to those that follow rain. The alternative attribution is left unnamed. The flags mark a wind and that it follows rain. Ulla reads the verse as a wind that comes after rain, so only that combination is the curse. -/
namespace Talmud.CloudsAndWindsAfterRain
open Catalog

def words : List String := ["תנא", "העבים", "והרוחות", "שניות", "למטר", "היכי", "דמי", "אמר", "עולא", "ואיתימא", "רבי", "יהודה", "דבתר", "מיטרא", "למימרא", "דמעליותא", "היא", "והכתיב", "(דברים", "כח,", "כד)", "יתן", "ה'", "את", "מטר", "ארצך", "אבק", "ועפר", "ואמר", "עולא", "ואיתימא", "רב", "יהודה", "זיקא", "דבתר", "מטרא"]

abbrev secondToRain (cloudsAndWinds afterRain : Bool) : Bool := cloudsAndWinds && afterRain
abbrev dustAndPowder (wind afterRain : Bool) : Bool := wind && afterRain

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 8).take 1 = ["עולא"]) else
  false

theorem textualCase (c a : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 12).take 2 = ["דבתר", "מיטרא"]) ∧
    (secondToRain c a = true → a = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

theorem consequence (w a : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 33).take 3 = ["זיקא", "דבתר", "מטרא"]) ∧
    (dustAndPowder w a = true ↔ w = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

end Talmud.CloudsAndWindsAfterRain
