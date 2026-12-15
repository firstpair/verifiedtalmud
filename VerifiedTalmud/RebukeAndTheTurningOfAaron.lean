import VerifiedTalmud.Catalog
/-! 97a:3. Fix Miriam’s reported condition. In the first reading the plural establishes rebuke alone. The baraita takes Aaron’s turning to indicate recovery from his own earlier affliction. The variables refer to having been affected. -/
namespace Talmud.RebukeAndTheTurningOfAaron
open Catalog

def words : List String := ["ואלא", "הכתיב", "בם", "ההוא", "בנזיפה", "בעלמא", "תניא", "כמאן", "דאמר", "אף", "אהרן", "נצטרע", "דכתיב", "(במדבר", "יב,", "י)", "ויפן", "אהרן", "אל", "מרים", "והנה", "מצורעת", "תנא", "שפנה", "מצרעתו"]

abbrev fits (baraita aaron miriam : Bool) := miriam = true ∧ (baraita = true → aaron = true)

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 10).take 1 = ["אהרן"]) else
  if p = «miriam» then decide ((words.drop 19).take 1 = ["מרים"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «aaron» = true ∧
     inPassage «miriam» = true ∧
     (words.drop 3).take 3 = ["ההוא", "בנזיפה", "בעלמא"] ∧
     (words.drop 16).take 6 = ["ויפן", "אהרן", "אל", "מרים", "והנה", "מצורעת"]) ∧
    (fits false a true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a m : Bool) :
    (inPassage «aaron» = true ∧
     inPassage «miriam» = true ∧
     (words.drop 9).take 3 = ["אף", "אהרן", "נצטרע"] ∧
     (words.drop 22).take 3 = ["תנא", "שפנה", "מצרעתו"]) ∧
    ((fits false a m ∧ ¬ fits true a m) ↔ a = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

end Talmud.RebukeAndTheTurningOfAaron
