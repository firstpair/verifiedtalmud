import VerifiedTalmud.Catalog
/-! 120a:6–7. The limbs went up on the altar and came down; the question is asked only where the fire had taken hold of them, and it is left unresolved. Rabba beside Rav Yosef is taken as bar Naḥmani. The paragraph does not say which of the two holds which view; only that they differ. -/
namespace Talmud.PrivateAltarLimbsAndNight
open Catalog

def paragraph6 : List String := ["מילתא", "דפשיטא", "ליה", "לרבה", "בחד", "גיסא", "ולרב", "יוסף", "בחד", "גיסא", "מיבעי", "ליה", "לרבי", "ינאי", "דבעי", "רבי", "ינאי", "אברי", "עולת", "במת", "יחיד", "שעלו", "למזבח", "וירדו", "מהו", "היכא", "דלא", "משלה", "בהן", "האור", "לא", "תיבעי", "לך", "כי", "תיבעי", "לך", "היכא", "דמשלה", "בהן", "האור", "מאי", "תיקו"]
def paragraph7 : List String := ["איתמר", "שחיטת", "לילה", "בבמת", "יחיד", "רב", "ושמואל", "חד", "אמר", "כשרה", "וחד", "אמר", "פסולה", "וקא", "מיפלגי", "בדרבי", "אלעזר"]

def words : List String := paragraph6 ++ paragraph7
abbrev inDoubt (cameDown fireTookHold : Bool) := cameDown && fireTookHold
def fits (a b : Bool) := a != b

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 1 = ["לרבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 2 = ["ולרב", "יוסף"]) else
  if p = «rabbi-yannai» then decide ((words.drop 14).take 3 = ["דבעי", "רבי", "ינאי"]) else
  if p = «rav» then decide ((words.drop 47).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 48).take 1 = ["ושמואל"]) else
  false

theorem textualCase (d f : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 25).take 17 = ["היכא", "דלא", "משלה", "בהן", "האור", "לא", "תיבעי", "לך", "כי", "תיבעי", "לך", "היכא", "דמשלה", "בהן", "האור", "מאי", "תיקו"]) ∧
    (inDoubt d f = true ↔ (d = true ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases f <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 49).take 6 = ["חד", "אמר", "כשרה", "וחד", "אמר", "פסולה"]) ∧
    (fits a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PrivateAltarLimbsAndNight
