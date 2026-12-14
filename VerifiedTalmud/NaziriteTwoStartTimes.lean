import VerifiedTalmud.Catalog
/-! 54a:6–7. Compare the first proposed threshold at sunset with the second at the offering. Use an ordered clock and hold other purification requirements fixed. At the sunset threshold, the offering condition is still unmet precisely when there is a positive delay. The discussion chooses the offering reading for the earlier clause. -/
namespace Talmud.NaziriteTwoStartTimes
open Catalog

def paragraph6 : List String := ["איבעיא", "להו", "הא", "דקתני", "עד", "שיטהר", "בשביעי", "קאי", "עד", "דעביד", "הערב", "שמש", "ומני", "ר\"א", "היא", "או", "דילמא", "בשמיני", "קאי", "ומאי", "עד", "שיטהר", "עד", "שיביא", "קרבנותיו", "ומני", "רבנן", "היא"]
def paragraph7 : List String := ["תא", "שמע", "מדקתני", "סיפא", "מתחיל", "ומונה", "מיד", "הא", "רישא", "מאי", "עד", "שיטהר", "עד", "שיביא", "קרבנותיו", "ומני", "רבנן", "היא", "דאמרי", "נזירות", "דטהרה", "עד", "שמיני", "לא", "חיילא:"]

def words : List String := paragraph6 ++ paragraph7
def ready (view : Person) (sunset offering now : Nat) := if view = «rabbi-eliezer-b-hyrcanus» then sunset ≤ now else offering ≤ now

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 13).take 1 = ["ר\"א"]) else
  false

theorem textualCase (sunset offering now : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 4 = ["עד", "דעביד", "הערב", "שמש"] ∧
     (words.drop 22).take 3 = ["עד", "שיביא", "קרבנותיו"]) ∧
    (sunset ≤ offering → ((ready «rabbi-eliezer-b-hyrcanus» sunset offering now ↔ offering ≤ now) ↔ (now < sunset ∨ offering ≤ now))) := by
  refine ⟨by decide, ?_⟩
  simp [ready] <;> omega

theorem consequence (sunset offering : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 32).take 3 = ["מתחיל", "ומונה", "מיד"] ∧
     (words.drop 49).take 4 = ["עד", "שמיני", "לא", "חיילא:"]) ∧
    (sunset ≤ offering → ((ready «rabbi-eliezer-b-hyrcanus» sunset offering sunset ∧ ¬ offering ≤ sunset) ↔ 0 < offering - sunset)) := by
  refine ⟨by decide, ?_⟩
  simp [ready] <;> omega

end Talmud.NaziriteTwoStartTimes
