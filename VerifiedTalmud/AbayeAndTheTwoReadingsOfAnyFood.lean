import VerifiedTalmud.Catalog
/-! 81a:1–4. Compare Rabba’s initial reading of “any” with the bread requirement for the courtyard raised by Abaye. Excluding water and salt, the two tests give different answers exactly for food other than bread. Rabba bar bar Ḥana shifts the issue to whether bread must be whole. Relative to Rabbi Yehoshua’s rule, his reading adds precisely a piece of bread, and still excludes every nonbread item. -/
namespace Talmud.AbayeAndTheTwoReadingsOfAnyFood
open Catalog

def paragraph1 : List String := ["גמ׳", "תנינא", "חדא", "זימנא", "בכל", "מערבין", "ומשתתפין", "חוץ", "מן", "המים", "והמלח"]
def paragraph2 : List String := ["אמר", "רבה", "לאפוקי", "מדרבי", "יהושע", "דאמר", "ככר", "אין", "מידי", "אחרינא", "לא", "קמשמע", "לן", "בכל"]
def paragraph3 : List String := ["איתיביה", "אביי", "בכל", "מערבין", "עירובי", "חצירות", "ובכל", "משתתפין", "שיתופי", "מבואות", "ולא", "אמרו", "לערב", "בפת", "אלא", "בחצר", "בלבד", "מאן", "שמעת", "ליה", "דאמר", "פת", "אין", "מידי", "אחרינא", "לא", "רבי", "יהושע", "וקתני", "בכל"]
def paragraph4 : List String := ["אלא", "אמר", "רבה", "בר", "בר", "חנה", "לאפוקי", "מדרבי", "יהושע", "דאמר", "שלימה", "אין", "פרוסה", "לא", "קמשמע", "לן", "בכל"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
def narrow (bread whole : Bool) := bread && whole
def pieces (bread : Bool) := bread
def broad (water salt : Bool) := !(water || salt)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 12).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((words.drop 26).take 1 = ["אביי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 57).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 51).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase (w s b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 4).take 7 = ["בכל", "מערבין", "ומשתתפין", "חוץ", "מן", "המים", "והמלח"] ∧
     (words.drop 17).take 5 = ["ככר", "אין", "מידי", "אחרינא", "לא"] ∧
     (words.drop 39).take 3 = ["אלא", "בחצר", "בלבד"]) ∧
    ((w || s) = false → (broad w s ≠ pieces b ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> cases b <;> decide

theorem consequence (b w : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 25).take 2 = ["איתיביה", "אביי"] ∧
     (words.drop 55).take 14 = ["אלא", "אמר", "רבה", "בר", "בר", "חנה", "לאפוקי", "מדרבי", "יהושע", "דאמר", "שלימה", "אין", "פרוסה", "לא"]) ∧
    ((pieces b ≠ narrow b w ↔ b = true ∧ w = false) ∧ pieces false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases w <;> decide

end Talmud.AbayeAndTheTwoReadingsOfAnyFood
