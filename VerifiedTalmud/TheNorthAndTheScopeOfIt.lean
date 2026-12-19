import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 55b:11–13. For the singled-out sin offering assume north is already prescribed. The baraita gives the repetition force even after slaughter, making location indispensable. The objection attributed to Rav Adda bar Ahava, or left anonymous, asks if a distant detail restricts the class to the ruler’s goat. A further general precedent defeats this restriction. The objection remains under discussion. -/
namespace Talmud.TheNorthAndTheScopeOfIt
open Catalog

def paragraph11 : List String := ["וכי", "אנו", "מכאן", "למידין", "והלא", "כבר", "נאמר", "(ויקרא", "ו,", "יח)", "במקום", "אשר", "תשחט", "העולה", "תשחט", "החטאת", "הא", "למה", "זה", "יצא", "לקובעו", "שאם", "לא", "שחט", "אותו", "בצפון", "פסלו"]
def paragraph12 : List String := ["אתה", "אומר", "לכך", "יצאת", "או", "אינו", "אלא", "שזה", "טעון", "צפון", "ואין", "אחר", "טעון", "צפון", "ת\"ל", "(ויקרא", "ד,", "כט)", "ושחט", "את", "החטאת", "במקום", "(אשר", "ישחט", "את)", "העולה", "זה", "בנה", "אב", "לכל", "חטאות", "שטעונות", "צפון"]
def paragraph13 : List String := ["טעמא", "דכתב", "רחמנא", "ושחט", "את", "החטאת", "הא", "לאו", "הכי", "הוה", "אמינא", "שזה", "טעון", "צפון", "ואין", "אחר", "טעון", "צפון", "מ\"ט"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
def context55bp10 : List String := ["מתיב", "רב", "אדא", "בר", "אהבה", "ואמרי", "לה", "כדי", "וכלל", "ופרט", "המרוחקין", "זה", "מזה", "אין", "דנין", "אותן", "בכלל", "ופרט", "והתניא", "(ויקרא", "ד,", "כד)", "ושחט", "אותו", "במקום", "אשר", "ישחט", "העולה", "לפני", "ה'", "חטאת", "הוא", "היכן", "עולה", "נשחטת", "בצפון", "אף", "זה", "בצפון"]
def context55bp14 : List String := ["לאו", "משום", "דהוה", "כלל", "ופרט", "ואע\"ג", "דמרוחקין", "זה", "מזה", "דנין", "אותן", "בכלל", "ופרט"]
def required (narrow additional ruler : Bool) := !narrow || additional || ruler
def valid (mustNorth binding north : Bool) := !mustNorth || !binding || north
def inPassage (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((context55bp10.drop 0).take 8 = ["מתיב", "רב", "אדא", "בר", "אהבה", "ואמרי", "לה", "כדי"]) else
  false

theorem textualCase (north : Bool) :
    ((words.drop 10).take 6 = ["במקום", "אשר", "תשחט", "העולה", "תשחט", "החטאת"] ∧
     (words.drop 20).take 7 = ["לקובעו", "שאם", "לא", "שחט", "אותו", "בצפון", "פסלו"]) ∧
    (((context55bp10.drop 22).take 10 = ["ושחט", "אותו", "במקום", "אשר", "ישחט", "העולה", "לפני", "ה'", "חטאת", "הוא"]) ∧ (valid true false north ≠ valid true true north ↔ north = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases north <;> decide

theorem consequence (narrow ruler : Bool) :
    (inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     (words.drop 34).take 7 = ["שזה", "טעון", "צפון", "ואין", "אחר", "טעון", "צפון"] ∧
     (words.drop 53).take 7 = ["זה", "בנה", "אב", "לכל", "חטאות", "שטעונות", "צפון"] ∧
     (words.drop 66).take 13 = ["הא", "לאו", "הכי", "הוה", "אמינא", "שזה", "טעון", "צפון", "ואין", "אחר", "טעון", "צפון", "מ\"ט"]) ∧
    (((context55bp10.drop 22).take 10 = ["ושחט", "אותו", "במקום", "אשר", "ישחט", "העולה", "לפני", "ה'", "חטאת", "הוא"] ∧ (context55bp14.drop 0).take 5 = ["לאו", "משום", "דהוה", "כלל", "ופרט"]) ∧ (required narrow true ruler = true ∧ (required narrow false ruler = false ↔ narrow = true ∧ ruler = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases narrow <;> cases ruler <;> decide

end Talmud.TheNorthAndTheScopeOfIt
