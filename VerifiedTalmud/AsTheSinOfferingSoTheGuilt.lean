import VerifiedTalmud.Catalog
/-! 11a:17–19. The flags mark that “it is” is written of the offering and that it is a sin offering. The reason is the word “it is”, written of both the sin offering and the sinner’s meal offering. ר"ש is taken as Rabbi Shimon bar Yochai, the Tanna whose view is discussed. Rav Yehuda son of Rabbi Hiyya is identified with the catalog’s Yehudah b. Hiyya. The flags mark the juxtaposition and an animal offering. Just as the sin offering requires laying on of hands, so does the guilt offering. -/
namespace Talmud.AsTheSinOfferingSoTheGuilt
open Catalog

def paragraph17 : List String := ["ור\"ש", "האי", "קרא", "מפיק", "ליה", "להכי", "ומפיק", "ליה", "להכי"]
def paragraph18 : List String := ["עיקר", "קרא", "לכדרב", "יהודה", "בריה", "דרבי", "חייא", "הוא", "דאתא", "ומנחת", "חוטא", "דפסולה", "שלא", "לשמה", "[טעמא", "אחרינא", "הוא]", "חטאת", "טעמא", "מאי", "דכתיב", "בה", "היא", "מנחת", "חוטא", "נמי", "כתיב", "בה", "היא"]
def paragraph19 : List String := ["ולרבנן", "למאי", "הלכתא", "איתקש", "אשם", "לחטאת", "לומר", "לך", "מה", "חטאת", "טעונה", "סמיכה", "אף", "אשם", "טעון", "סמיכה:"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev unfitNotForItsSake (writtenHi sinOffering : Bool) : Bool := writtenHi
abbrev needsLeaning (juxtaposed animalOffering : Bool) : Bool := juxtaposed && animalOffering

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["ור\"ש", "האי", "קרא"]) else
  if p = «yehudah-b-hiyya» then decide ((words.drop 11).take 5 = ["לכדרב", "יהודה", "בריה", "דרבי", "חייא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «yehudah-b-hiyya» = true ∧
     (words.drop 26).take 12 = ["חטאת", "טעמא", "מאי", "דכתיב", "בה", "היא", "מנחת", "חוטא", "נמי", "כתיב", "בה", "היא"]) ∧
    (unfitNotForItsSake true s = true ∧ unfitNotForItsSake false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «yehudah-b-hiyya» = true ∧
     (words.drop 46).take 7 = ["מה", "חטאת", "טעונה", "סמיכה", "אף", "אשם", "טעון"]) ∧
    (needsLeaning true true = true ∧ needsLeaning false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AsTheSinOfferingSoTheGuilt
