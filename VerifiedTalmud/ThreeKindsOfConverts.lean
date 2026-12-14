import VerifiedTalmud.Catalog
/-! 24b:4. A true flag marks an ulterior occasion such as those listed. The clause about the present time is read as conversion without such an occasion. Apply the same test to converts on account of lions, of dreams and in the days of Mordekhai and Esther. -/
namespace Talmud.ThreeKindsOfConverts
open Catalog

def words : List String := ["שהיה", "רבי", "נחמיה", "אומר", "אחד", "גירי", "אריות", "ואחד", "גירי", "חלומות", "ואחד", "גירי", "מרדכי", "ואסתר", "אינן", "גרים", "עד", "שיתגיירו", "בזמן", "הזה"]

abbrev valid (ulterior : Bool) := !ulterior

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 2).take 1 = ["נחמיה"]) else
  if p = «mordekhai» then decide ((words.drop 12).take 1 = ["מרדכי"]) else
  if p = «esther» then decide ((words.drop 13).take 1 = ["ואסתר"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «esther» = true ∧
     (words.drop 14).take 6 = ["אינן", "גרים", "עד", "שיתגיירו", "בזמן", "הזה"]) ∧
    (valid u = true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (a b c : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «esther» = true ∧
     (words.drop 4).take 10 = ["אחד", "גירי", "אריות", "ואחד", "גירי", "חלומות", "ואחד", "גירי", "מרדכי", "ואסתר"]) ∧
    ((valid a = false ∧ valid b = false ∧ valid c = false) ↔ (a && b && c) = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.ThreeKindsOfConverts
