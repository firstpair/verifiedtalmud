import VerifiedTalmud.Catalog
/-! 35b:13–15. Olive oil is improved, yet Rav Yehuda in Shmuel’s name, and Rabbi Yitzḥak in Rabbi Yoḥanan’s, rule its blessing is “Who creates the fruit of the tree”. The first flag is that the product is improved; the second that it sustains. Wine sustains and oil does not; so only wine, improved and sustaining, receives its own blessing. -/
namespace Talmud.WineSustainsOilDoesNot
open Catalog

def paragraph13 : List String := ["חוץ", "מן", "היין", "וכו':", "מאי", "שנא", "יין", "אילימא", "משום", "דאשתני", "לעלויא", "אשתני", "לברכה", "והרי", "שמן", "דאשתני", "לעלויא", "ולא", "אשתני", "לברכה", "דאמר", "רב", "יהודה", "אמר", "שמואל", "וכן", "א\"ר", "יצחק", "א\"ר", "יוחנן", "שמן", "זית", "מברכין", "עליו", "בפה\"ע"]
def paragraph14 : List String := ["אמרי", "התם", "משום", "דלא", "אפשר", "היכי", "נבריך", "נבריך", "בורא", "פרי", "הזית", "פירא", "גופיה", "זית", "אקרי"]
def paragraph15 : List String := ["ונבריך", "עליה", "בורא", "פרי", "עץ", "זית", "אלא", "אמר", "מר", "זוטרא", "חמרא", "זיין", "משחא", "לא", "זיין"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev ownBlessing (improved sustains : Bool) := improved && sustains

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 21).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 24).take 1 = ["שמואל"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 26).take 2 = ["א\"ר", "יצחק"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «mar-zutra» then decide ((words.drop 58).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 13).take 7 = ["והרי", "שמן", "דאשתני", "לעלויא", "ולא", "אשתני", "לברכה"]) ∧
    (ownBlessing true false = false ∧ ownBlessing false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 60).take 5 = ["חמרא", "זיין", "משחא", "לא", "זיין"]) ∧
    (ownBlessing true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WineSustainsOilDoesNot
