import VerifiedTalmud.Catalog
/-! 55b:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TabernacleWindow
open Catalog

def words : List String := ["במערבא", "מתני", "הכי", "אמר", "רב", "יעקב", "בר", "אחא", "אמר", "רב", "אשי", "שלמים", "ששחטן", "קודם", "שיפתחו", "דלתות", "ההיכל", "פסולים", "ובמשכן", "קודם", "שיעמידו", "לוים", "את", "המשכן", "ולאחר", "שיפרקו", "לוים", "את", "המשכן", "פסולים"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-ashi» then atWords ["רב", "אשי"] else
  []

theorem premise :
    witness «rav-ashi» = [9] ∧
    atWords ["שלמים", "ששחטן", "קודם", "שיפתחו", "דלתות", "ההיכל", "פסולים"] = [11] := by decide

theorem analysis :
    witness «rav-ashi» = [9] ∧
    atWords ["קודם", "שיעמידו", "לוים", "את", "המשכן"] = [19] ∧
    atWords ["ולאחר", "שיפרקו", "לוים", "את", "המשכן", "פסולים"] = [24] := by decide

end Talmud.TabernacleWindow
