import VerifiedTalmud.Catalog
/-! 21b:1–2. For the configurations discussed, the extra voice may translate but may not join the reader. The named exceptional example covers Hallel and Megilla. The explanation appeals to attentive listening. Ten is an example without an inferred upper limit. -/
namespace Talmud.SimultaneousReadersAndInterpreters
open Catalog

def paragraph1 : List String := ["תנא", "מה", "שאין", "כן", "בתורה", "תנו", "רבנן", "בתורה", "אחד", "קורא", "ואחד", "מתרגם", "ובלבד", "שלא", "יהא", "אחד", "קורא", "ושנים", "מתרגמין", "ובנביא", "אחד", "קורא", "ושנים", "מתרגמין", "ובלבד", "שלא", "יהו", "שנים", "קורין", "ושנים", "מתרגמין", "ובהלל", "ובמגילה", "אפילו", "עשרה", "קורין", "ועשרה", "מתרגמין"]
def paragraph2 : List String := ["מאי", "טעמא", "כיון", "דחביבה", "יהבי", "דעתייהו", "ושמעי:"]

def words : List String := paragraph1 ++ paragraph2
abbrev ordinary437 (prophets : Bool) (readers translators : Nat) := readers = 1 ∧ (translators = 1 ∨ (prophets = true ∧ translators = 2))
abbrev cited437 (cherished : Bool) (r t : Nat) := if cherished then r = 10 ∧ t = 10 else ordinary437 true r t

theorem textualCase  :
    ((words.drop 7).take 5 = ["בתורה", "אחד", "קורא", "ואחד", "מתרגם"] ∧
     (words.drop 19).take 5 = ["ובנביא", "אחד", "קורא", "ושנים", "מתרגמין"] ∧
     (words.drop 24).take 7 = ["ובלבד", "שלא", "יהו", "שנים", "קורין", "ושנים", "מתרגמין"]) ∧
    (ordinary437 false 1 1 ∧ ¬ ordinary437 false 1 2 ∧ ordinary437 true 1 2 ∧ ¬ ordinary437 true 2 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 31).take 7 = ["ובהלל", "ובמגילה", "אפילו", "עשרה", "קורין", "ועשרה", "מתרגמין"] ∧
     (words.drop 40).take 5 = ["כיון", "דחביבה", "יהבי", "דעתייהו", "ושמעי:"]) ∧
    (cited437 c 10 10 ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SimultaneousReadersAndInterpreters
