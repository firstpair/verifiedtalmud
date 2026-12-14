import VerifiedTalmud.Catalog
/-! 92a:1–3. The flags mark climbing onto the wall and bringing the fruit down to the houses. Bringing it down to the houses is forbidden. Each must climb up; one may not stand in his own place and eat. The Gemara asks how Rabbi Ḥiyya could know this if Rabbi did not teach it. -/
namespace Talmud.FruitOnTheWallBetweenCourtyards
open Catalog

def paragraph1 : List String := ["מי", "אמר", "ר'", "יוחנן", "הכי", "והא", "אמר", "רבי", "יוחנן", "הלכה", "כסתם", "משנה", "ותנן", "כותל", "שבין", "שתי", "חצירות", "גבוה", "עשרה", "ורוחב", "ארבעה", "מערבין", "שנים", "ואין", "מערבין", "אחד", "היו", "בראשו", "פירות", "אלו", "עולין", "מכאן", "ואוכלים", "ואלו", "עולין", "מכאן", "ואוכלים", "ובלבד", "שלא", "יורידו", "למטה"]
def paragraph2 : List String := ["מאי", "למטה", "למטה", "לבתים", "והא", "תני", "רבי", "חייא", "ובלבד", "שלא", "יהא", "זה", "עומד", "במקומו", "ואוכל", "וזה", "עומד", "במקומו", "ואוכל"]
def paragraph3 : List String := ["אמר", "ליה", "וכי", "רבי", "לא", "שנאה", "ר'", "חייא", "מנין", "לו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev mayEat (climbsUp bringsToHouse : Bool) := climbsUp && !bringsToHouse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 47).take 2 = ["רבי", "חייא"]) else
  if p = «rabi» then decide ((words.drop 63).take 3 = ["רבי", "לא", "שנאה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 37).take 4 = ["ובלבד", "שלא", "יורידו", "למטה"]) ∧
    (mayEat c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 49).take 7 = ["ובלבד", "שלא", "יהא", "זה", "עומד", "במקומו", "ואוכל"]) ∧
    (mayEat false b = false ∧ mayEat true false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FruitOnTheWallBetweenCourtyards
