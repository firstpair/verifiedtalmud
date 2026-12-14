import VerifiedTalmud.Catalog
/-! 42b:5–6. The first flag marks a human, the second urinating from the male place. Only in a human is it a doubt; an animal is judged by where it urinates. The first flag marks urinating from the female place, the second concern for an uncommon case. The answer is that this concern follows Rabbi Meir. -/
namespace Talmud.TumtumAnimalUrinating
open Catalog

def paragraph5 : List String := ["ורבי", "אלעזר", "כמאן", "סברא", "כי", "הא", "דאמר", "ריש", "לקיש", "לא", "אמרו", "טומטום", "ספק", "אלא", "באדם", "הואיל", "וזכרותו", "ונקבותו", "במקום", "אחד", "אבל", "בהמה", "מטיל", "מים", "במקום", "זכרות", "זכר", "מטיל", "מים", "במקום", "נקבות", "נקבה"]
def paragraph6 : List String := ["מתקיף", "לה", "רב", "אושעיא", "וליחוש", "שמא", "נהפכה", "זכרותו", "לנקבותו", "א\"ל", "כמאן", "כר\"מ", "דחייש", "למיעוטא"]

def words : List String := paragraph5 ++ paragraph6
abbrev certainMale (human urinatesMalePlace : Bool) := !human && urinatesMalePlace
abbrev certainFemale (urinatesFemalePlace worryMinority : Bool) := urinatesFemalePlace && !worryMinority

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 3 = ["דאמר", "ריש", "לקיש"]) else
  if p = «rav-hoshaya» then decide ((words.drop 34).take 2 = ["רב", "אושעיא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 9).take 6 = ["לא", "אמרו", "טומטום", "ספק", "אלא", "באדם"]) ∧
    (certainMale true u = false ∧ certainMale false u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 36).take 5 = ["וליחוש", "שמא", "נהפכה", "זכרותו", "לנקבותו"]) ∧
    (certainFemale f true = false ∧ certainFemale f false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TumtumAnimalUrinating
