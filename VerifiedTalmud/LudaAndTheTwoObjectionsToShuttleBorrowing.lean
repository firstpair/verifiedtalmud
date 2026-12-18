import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 96b:13. Test whether the proposed reconstruction forces a throw over the required distance. Staggering leaves a closer seating arrangement possible even if borrowing occurred. Luda’s teaching is applied to independent work with separate tools. The reconstruction requires both a forced distance and a reason to pass the shuttle. -/
namespace Talmud.LudaAndTheTwoObjectionsToShuttleBorrowing
open Catalog

def words : List String := ["ודילמא", "שלחופי", "הוו", "משלחפי", "ותו", "מי", "שאילי", "מהדדי", "והתניא", "לודא", "(שמות", "לו,", "ד)", "איש", "איש", "ממלאכתו", "אשר", "המה", "עושים", "ממלאכתו", "הוא", "עושה", "ואינו", "עושה", "ממלאכת", "חבירו"]

abbrev inference1596 (staggered independent : Bool) := !staggered && !independent

def inPassage (p : Person) : Bool :=
  if p = «luda-shabbat-96b» then decide ((words.drop 9).take 1 = ["לודא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «luda-shabbat-96b» = true ∧
     (words.drop 0).take 4 = ["ודילמא", "שלחופי", "הוו", "משלחפי"]) ∧
    (inference1596 true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «luda-shabbat-96b» = true ∧
     (words.drop 4).take 6 = ["ותו", "מי", "שאילי", "מהדדי", "והתניא", "לודא"] ∧
     (words.drop 19).take 7 = ["ממלאכתו", "הוא", "עושה", "ואינו", "עושה", "ממלאכת", "חבירו"]) ∧
    (inference1596 false i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.LudaAndTheTwoObjectionsToShuttleBorrowing
