import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 38a:1. Number the kinds of days: 0 for days fit for ziva, 1 for the counting days after them, 2 for the new count after a negation, and 3 for other days of menstruation. Rabbi Levi at 37b:21 sets the limit at 0 and Rav at 1. Rav Adda bar Ahava extends Rav’s reasoning to 2. Use the same numbering. Labor pains do not make blood pure when it begins during days of menstruation outside these counts. -/
namespace Talmud.DaysOfTheNewCount
open Catalog

def words : List String := ["אפי'", "ימים", "הראויין", "לספירת", "סתירת", "זבה"]

def context37bp21 : List String := ["א\"ר", "לוי", "אין", "הולד", "מטהר", "אלא", "ימים", "הראויין", "להיות", "בהן", "זבה", "ורב", "אמר", "אפי'", "בימים", "הראויין", "לספירת", "זבה", "אמר", "רב", "אדא", "בר", "אהבה", "ולטעמיה", "דרב"]
abbrev pure2152 (limit day : Nat) := day ≤ limit
def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((context37bp21.drop 0).take 2 = ["א\"ר", "לוי"]) else
  if p = «rav» then decide ((context37bp21.drop 11).take 1 = ["ורב"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((context37bp21.drop 19).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     (words.drop 0).take 6 = ["אפי'", "ימים", "הראויין", "לספירת", "סתירת", "זבה"]) ∧
    ((pure2152 2 d ∧ ¬ pure2152 1 d) ↔ d = 2) := by
  refine ⟨by decide, ?_⟩
  unfold pure2152
  omega

theorem consequence (d : Nat) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     (words.drop 0).take 6 = ["אפי'", "ימים", "הראויין", "לספירת", "סתירת", "זבה"]) ∧
    ((¬ pure2152 0 d ∧ ¬ pure2152 1 d ∧ ¬ pure2152 2 d) ↔ 2 < d) := by
  refine ⟨by decide, ?_⟩
  unfold pure2152
  omega

end Talmud.DaysOfTheNewCount
