import VerifiedTalmud.Catalog
/-! 5a:4. Parallel clauses about counting days. -/
namespace Talmud.CountingMonthFestival
open Catalog

def words : List String := ["נפקא", "להו", "מדתני", "רבה", "בר", "שמואל", "דתני", "רבה", "בר", "שמואל", "אמרה", "תורה", "מנה", "ימים", "וקדש", "חדש", "מנה", "ימים", "וקדש", "עצרת", "מה", "חדש", "למנויו", "אף", "עצרת", "למנויו"]

def command (p : Person) (festival : Bool) :=
  if p = «rabbah-bar-shmuel» then (words.drop (if festival then 16 else 12)).take 4 else []
theorem parallel : (command «rabbah-bar-shmuel» true).take 3 = (command «rabbah-bar-shmuel» false).take 3 ∧
    (command «rabbah-bar-shmuel» false).take 3 = ["מנה","ימים","וקדש"] := by decide
theorem matchTargets (b : Bool) :
    (command «rabbah-bar-shmuel» b).getLast? = words[if b then 24 else 21]? ∧ words[22]? = words[25]? ∧
    (command «rabbah-bar-shmuel» b).getLast? ≠ (command «rabbah-bar-shmuel» (!b)).getLast? := by cases b <;> decide

end Talmud.CountingMonthFestival
