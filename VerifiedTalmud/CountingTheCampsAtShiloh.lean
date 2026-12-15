import VerifiedTalmud.Catalog
/-! 116b:18–19. Use one fixed sanctuary camp and two binary membership flags. Rabbi Shimon’s count alone leaves two assignments. Add Rabba’s premise to the two-camp report. The Israelite camp then cannot be separate. -/
namespace Talmud.CountingTheCampsAtShiloh
open Catalog

def paragraph18 : List String := ["תניא", "רשב\"י", "אומר", "עוד", "אחרת", "היתה", "וחיל", "עזרת", "נשים", "היא", "ולא", "היו", "עונשין", "עליה", "ובשילה", "לא", "היו", "אלא", "שני", "מחנות", "בלבד"]
def paragraph19 : List String := ["הי", "מינייהו", "לא", "הוה", "אמר", "רבה", "מסתברא", "דמחנה", "לויה", "הואי", "דאי", "סלקא", "דעתך", "מחנה", "לויה", "לא", "הואי"]

def words : List String := paragraph18 ++ paragraph19
abbrev camps70 (levite israelite : Bool) := 1 + levite.toNat + israelite.toNat

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 1 = ["רשב\"י"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 26).take 1 = ["רבה"]) else
  false

theorem textualCase (l i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 14).take 7 = ["ובשילה", "לא", "היו", "אלא", "שני", "מחנות", "בלבד"] ∧
     (words.drop 21).take 4 = ["הי", "מינייהו", "לא", "הוה"]) ∧
    (camps70 l i = 2 ↔ l ≠ i) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 25).take 6 = ["אמר", "רבה", "מסתברא", "דמחנה", "לויה", "הואי"]) ∧
    (camps70 true i = 2 ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.CountingTheCampsAtShiloh
