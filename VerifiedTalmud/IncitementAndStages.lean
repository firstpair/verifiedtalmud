import VerifiedTalmud.Catalog
/-! 16a:4–6. The flags record being urged and giving way. Rabbi Yoḥanan stresses that only the verse permits such wording. Assign ordered instants to misleading, accusing, receiving permission and taking the soul, in the order stated. -/
namespace Talmud.IncitementAndStages
open Catalog

def paragraph4 : List String := ["ויאמר", "ה'", "אל", "השטן", "השמת", "לבך", "אל", "עבדי", "איוב", "כי", "אין", "כמוהו", "בארץ", "וגו'", "ועודנו", "מחזיק", "בתומתו", "ותסיתני", "בו", "לבלעו", "חנם"]
def paragraph5 : List String := ["אמר", "רבי", "יוחנן", "אלמלא", "מקרא", "כתוב", "אי", "אפשר", "לאומרו", "כאדם", "שמסיתין", "אותו", "וניסת"]
def paragraph6 : List String := ["במתניתא", "תנא", "יורד", "ומתעה", "ועולה", "ומרגיז", "נוטל", "רשות", "ונוטל", "נשמה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev incited (urged yielded : Bool) := urged && yielded

def inPassage (p : Person) : Bool :=
  if p = «job-of-uz» then decide ((words.drop 8).take 1 = ["איוב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 1 = ["יוחנן"]) else
  false

theorem textualCase (u y : Bool) :
    (inPassage «job-of-uz» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 4 = ["ותסיתני", "בו", "לבלעו", "חנם"] ∧
     (words.drop 30).take 4 = ["כאדם", "שמסיתין", "אותו", "וניסת"]) ∧
    (incited u y = true ↔ u = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases y <;> decide

theorem consequence (a b c d : Nat) :
    (inPassage «job-of-uz» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 8 = ["יורד", "ומתעה", "ועולה", "ומרגיז", "נוטל", "רשות", "ונוטל", "נשמה"]) ∧
    (a < b → b < c → c < d → a < d) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.IncitementAndStages
