import VerifiedTalmud.Catalog
/-! 26a:17–18. The first flag marks a Torah scroll burned, the second evil tidings that were news. The verse faults them for not rending, so burning the scroll alone requires rending. With the flags as above: Rav Pappa suggests the tidings; Abaye answers that the tidings were not news at that hour, so without the burning there was no cause. -/
namespace Talmud.RendingForTheBurnedScroll
open Catalog

def paragraph17 : List String := ["(איכה", "א,", "ה)", "היו", "צריה", "לראש", "אמר", "להו", "מאן", "אמרה", "(איכה", "א,", "ה)", "כי", "ה'", "הוגה", "על", "רוב", "פשעיה", "מיד", "קדר", "כל", "אזכרות", "שבה", "ושרפן", "באש", "והיינו", "דכתיב", "(ירמיהו", "לו,", "כד)", "ולא", "פחדו", "ולא", "קרעו", "את", "בגדיהם", "מכלל", "דבעו", "למיקרע"]
def paragraph18 : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "אימר", "משום", "שמועות", "הרעות", "א\"ל", "שמועות", "רעות", "בההיא", "שעתא", "מי", "הוו"]

def words : List String := paragraph17 ++ paragraph18
abbrev mustRend (scrollBurned newEvilTidings : Bool) := scrollBurned || newEvilTidings

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 40).take 5 = ["אמר", "ליה", "רב", "פפא", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 44).take 1 = ["לאביי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 31).take 6 = ["ולא", "פחדו", "ולא", "קרעו", "את", "בגדיהם"]) ∧
    (mustRend true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 50).take 6 = ["שמועות", "רעות", "בההיא", "שעתא", "מי", "הוו"]) ∧
    (mustRend false false = false ∧ mustRend true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RendingForTheBurnedScroll
