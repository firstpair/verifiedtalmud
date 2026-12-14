import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 9a:13–14. The first flag marks a request by many, the second an individual who asks on behalf of many. Moses counts as many. They were regularly before Rava and after his death came before Rav Pappa. -/
namespace Talmud.RavasStudentsBeforeRavPappa
open Catalog

def paragraph13 : List String := ["אלמא", "אשכחן", "פרנסה", "בשביל", "יחיד", "שאני", "משה", "כיון", "דלרבים", "הוא", "בעי", "כרבים", "דמי"]
def paragraph14 : List String := ["רב", "הונא", "בר", "מנוח", "ורב", "שמואל", "בר", "אידי", "ורב", "חייא", "מווסתניא", "הוו", "שכיחי", "קמיה", "דרבא", "כי", "נח", "נפשיה", "דרבא", "אתו", "לקמיה", "דרב", "פפא", "כל", "אימת", "דהוה", "אמר", "להו", "שמעתא", "ולא", "הוה", "מסתברא", "להו", "הוו", "מרמזי", "אהדדי", "חלש", "דעתיה"]

def words : List String := paragraph13 ++ paragraph14
abbrev granted (many askedForMany : Bool) := many || askedForMany
abbrev teacher (afterRavasDeath : Bool) : Person := if afterRavasDeath then «rav-pappa» else «rava»
abbrev students : List Person := [«rav-huna-b-manoah», «rav-shmuel-b-idi», «rav-hiyya-of-vastanya»]

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 5).take 2 = ["שאני", "משה"]) else
  if p = «rav-huna-b-manoah» then decide ((words.drop 13).take 4 = ["רב", "הונא", "בר", "מנוח"]) else
  if p = «rav-shmuel-b-idi» then decide ((words.drop 17).take 4 = ["ורב", "שמואל", "בר", "אידי"]) else
  if p = «rav-hiyya-of-vastanya» then decide ((words.drop 21).take 3 = ["ורב", "חייא", "מווסתניא"]) else
  if p = «rava» then decide ((words.drop 26).take 2 = ["קמיה", "דרבא"]) else
  if p = «rav-pappa» then decide ((words.drop 33).take 3 = ["לקמיה", "דרב", "פפא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «moses» = true ∧
     inPassage «rav-huna-b-manoah» = true ∧
     inPassage «rav-shmuel-b-idi» = true ∧
     inPassage «rav-hiyya-of-vastanya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 5).take 8 = ["שאני", "משה", "כיון", "דלרבים", "הוא", "בעי", "כרבים", "דמי"]) ∧
    (granted false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «moses» = true ∧
     inPassage «rav-huna-b-manoah» = true ∧
     inPassage «rav-shmuel-b-idi» = true ∧
     inPassage «rav-hiyya-of-vastanya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 24).take 12 = ["הוו", "שכיחי", "קמיה", "דרבא", "כי", "נח", "נפשיה", "דרבא", "אתו", "לקמיה", "דרב", "פפא"]) ∧
    (teacher false = «rava» ∧ teacher true = «rav-pappa» ∧ students.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavasStudentsBeforeRavPappa
