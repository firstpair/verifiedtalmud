import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 139b:12–14. The flags mark that the wine is clear and that it is pressing time. Zeiri: clear wine and water may go into the strainer on Shabbat, not cloudy. Same flags. Rabban Shimon ben Gamliel (the second of the name, the baraita’s tanna) lets one pour wine with its lees; Zeiri: that is at pressing time. Rav Shimi bar Ḥiyya adds that one must not make a hollow in the cloth. -/
namespace Talmud.ZeiriOnTheShabbatStrainer
open Catalog

def paragraph12 : List String := ["גמ׳", "אמר", "זעירי", "נותן", "אדם", "יין", "צלול", "ומים", "צלולין", "לתוך", "המשמרת", "בשבת", "ואינו", "חושש", "אבל", "עכורין", "לא"]
def paragraph13 : List String := ["מיתיבי", "רבן", "שמעון", "בן", "גמליאל", "אומר", "טורד", "אדם", "חבית", "של", "יין", "יינה", "ושמריה", "ונותן", "לתוך", "המשמרת", "בשבת", "ואינו", "חושש", "תרגמה", "זעירי", "בין", "הגיתות", "שנו:"]
def paragraph14 : List String := ["מסננין", "את", "היין", "בסודרין:", "אמר", "רב", "שימי", "בר", "חייא", "ובלבד", "שלא", "יעשה", "גומא:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev mayPour (clear atPresses : Bool) : Bool := clear || atPresses

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 2).take 1 = ["זעירי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 18).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rav-shimi-b-hiyya» then decide ((words.drop 47).take 3 = ["שימי", "בר", "חייא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «zeiri» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-shimi-b-hiyya» = true ∧
     (words.drop 3).take 9 = ["נותן", "אדם", "יין", "צלול", "ומים", "צלולין", "לתוך", "המשמרת", "בשבת"]) ∧
    (mayPour c false = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «zeiri» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-shimi-b-hiyya» = true ∧
     (words.drop 23).take 7 = ["טורד", "אדם", "חבית", "של", "יין", "יינה", "ושמריה"]) ∧
    (mayPour c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ZeiriOnTheShabbatStrainer
