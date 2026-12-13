import VerifiedTalmud.Catalog
/-! 93a:8. Among Rav, Shmuel, and Rabbi Yoḥanan, the three accounts of Daniel’s absence assign different missions. A mission uniquely identifies its teller in this list. Coding the river project as zero and the two errands as positive, excluding the river project leaves exactly the accounts of Shmuel and Rabbi Yoḥanan. -/
namespace Talmud.ThreeAccountsOfDaniel
open Catalog

def words : List String := ["ודניאל", "להיכן", "אזל", "אמר", "רב", "למיכרא", "נהרא", "רבא", "בטבריא", "ושמואל", "אמר", "לאתויי", "ביזרא", "דאספסתא", "ור'", "יוחנן", "אמר", "לאתויי", "חזירי", "דאלכסנדריא", "של", "מצרים", "איני", "והתניא", "תודוס", "הרופא", "אמר", "אין", "פרה", "וחזירה", "יוצא", "מאלכסנדריא", "של", "מצרים", "שאין", "חותכין", "האם", "שלה", "בשביל", "שלא", "תלד", "זוטרי", "אייתי", "בלא", "דעתייהו"]

def mission (p : Person) := if p = «rav» then 0 else if p = «shmuel-(amora)» then 1 else 2
def teller (p : Person) := p = «rav» ∨ p = «shmuel-(amora)» ∨ p = «rabbi-yochanan-b-napacha»

def inPassage (p : Person) : Bool :=
  if p = «daniel» then decide ((words.drop 0).take 1 = ["ודניאל"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "למיכרא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["ושמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 3 = ["יוחנן", "אמר", "לאתויי"]) else
  false

theorem textualCase (p q : Person) :
    (inPassage «daniel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 4 = ["למיכרא", "נהרא", "רבא", "בטבריא"] ∧
     (words.drop 11).take 3 = ["לאתויי", "ביזרא", "דאספסתא"] ∧
     (words.drop 17).take 5 = ["לאתויי", "חזירי", "דאלכסנדריא", "של", "מצרים"]) ∧
    (teller p → teller q → (mission p = mission q ↔ p = q)) := by
  refine ⟨by decide, ?_⟩
  unfold teller
  rintro (rfl|rfl|rfl) (rfl|rfl|rfl) <;> decide

theorem consequence (p : Person) :
    (inPassage «daniel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 3 = ["ושמואל", "אמר", "לאתויי"] ∧
     (words.drop 15).take 7 = ["יוחנן", "אמר", "לאתויי", "חזירי", "דאלכסנדריא", "של", "מצרים"]) ∧
    (teller p → (0 < mission p ↔ p = «shmuel-(amora)» ∨ p = «rabbi-yochanan-b-napacha»)) := by
  refine ⟨by decide, ?_⟩
  unfold teller
  rintro (rfl|rfl|rfl) <;> decide

end Talmud.ThreeAccountsOfDaniel
