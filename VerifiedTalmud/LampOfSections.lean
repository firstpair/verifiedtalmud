import VerifiedTalmud.Catalog
/-! 88b:10–12. A true flag means the lamp could be detached from the candelabrum. Count removing, setting down and wiping as preparation, and adding oil and lighting as completion. -/
namespace Talmud.LampOfSections
open Catalog

def paragraph10 : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "יהודה", "אמר", "רב", "ששת", "נר", "שבמקדש", "של", "פרקים", "הוה"]
def paragraph11 : List String := ["קסבר", "כי", "כתיב", "(שמות", "כה,", "לט)", "ככר", "ומקשה", "אמנורה", "ונרותיה", "כתיב", "כיון", "דמיבעיא", "הטבה", "אי", "לאו", "דפרקים", "הוי", "לא", "הוה", "מטייבא", "ליה"]
def paragraph12 : List String := ["מיתיבי", "כיצד", "עושה", "מסלקן", "ומניחן", "באוהל", "ומקנחן", "בספוג", "ונותן", "בהן", "שמן", "ומדליקן"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev canTrim (detachable : Bool) := detachable

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-bar-yehuda» then decide ((words.drop 2).take 4 = ["הונא", "בריה", "דרב", "יהודה"]) else
  if p = «rav-sheshet» then decide ((words.drop 8).take 1 = ["ששת"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 9).take 5 = ["נר", "שבמקדש", "של", "פרקים", "הוה"] ∧
     (words.drop 28).take 8 = ["אי", "לאו", "דפרקים", "הוי", "לא", "הוה", "מטייבא", "ליה"]) ∧
    (canTrim d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 39).take 9 = ["מסלקן", "ומניחן", "באוהל", "ומקנחן", "בספוג", "ונותן", "בהן", "שמן", "ומדליקן"]) ∧
    (a = 3 → b = 2 → a + b = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LampOfSections
