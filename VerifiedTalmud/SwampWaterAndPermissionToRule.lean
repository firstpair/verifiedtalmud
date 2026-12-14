import VerifiedTalmud.Catalog
/-! 5b:6–8. A student taught that egg liquid does not make food susceptible to impurity, and they heard “swamp water”. Real water does make it susceptible; egg liquid does not. The first flag is water; the second liquid from eggs. A student may not issue rulings unless he takes permission from his teacher. The first flag is permission; the second that the one ruling is a student. -/
namespace Talmud.SwampWaterAndPermissionToRule
open Catalog

def paragraph6 : List String := ["דתניא", "פעם", "אחת", "הלך", "רבי", "למקום", "אחד", "וראה", "בני", "אדם", "שמגבלין", "עיסותיהם", "בטומאה", "אמר", "להם", "מפני", "מה", "אתם", "מגבלין", "עיסותיכם", "בטומאה", "אמרו", "לו", "תלמיד", "אחד", "בא", "לכאן", "והורה", "לנו", "מי", "בצעים", "אין", "מכשירין", "והוא", "מי", "ביצים", "דרש", "להו", "ואינהו", "סבור", "מי", "בצעים", "קאמר"]
def paragraph7 : List String := ["וטעו", "נמי", "בהא", "מי", "קרמיון", "ומי", "פיגה", "פסולין", "מפני", "שהן", "מי", "(בצעים)", "ואינהו", "סבור", "מדלגבי", "חטאת", "פסילי", "אכשורי", "נמי", "לא", "מכשרי", "ולא", "היא", "התם", "לענין", "חטאת", "בעינן", "מים", "חיים", "הכא", "אכשורי", "כל", "דהו", "מכשרי"]
def paragraph8 : List String := ["תנא", "באותה", "שעה", "גזרו", "תלמיד", "אל", "יורה", "אלא", "אם", "כן", "נוטל", "רשות", "מרבו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev enablesImpurity (isWater fromEggs : Bool) := isWater && !fromEggs
abbrev mayRule (permitted isStudent : Bool) := !isStudent || permitted

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 3).take 2 = ["הלך", "רבי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 29).take 9 = ["מי", "בצעים", "אין", "מכשירין", "והוא", "מי", "ביצים", "דרש", "להו"]) ∧
    (enablesImpurity w true = false ∧ enablesImpurity true false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 78).take 12 = ["באותה", "שעה", "גזרו", "תלמיד", "אל", "יורה", "אלא", "אם", "כן", "נוטל", "רשות", "מרבו"]) ∧
    (mayRule p true = p ∧ mayRule p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SwampWaterAndPermissionToRule
