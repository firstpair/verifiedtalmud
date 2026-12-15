import VerifiedTalmud.Catalog
/-! 84a:19. A baraita quotes Rabbi Eliezer (ben Hyrcanus, named in full in the Gemara’s reply): an actual eye; flags: he says so, the Gemara accepts the literal sense. It asks how one could think so: Rabbi Eliezer does not disagree with all the other tanna’im, so the literal reading is set aside. -/
namespace Talmud.AnEyeForAnEyeNotLiterally
open Catalog

def words : List String := ["תניא", "ר\"א", "אומר", "עין", "תחת", "עין", "ממש", "ממש", "סלקא", "דעתך", "רבי", "אליעזר", "לית", "ליה", "ככל", "הני", "תנאי"]

abbrev literalReading (eliezerSays gemaraAccepts : Bool) : Bool := eliezerSays && gemaraAccepts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 4 = ["עין", "תחת", "עין", "ממש"]) ∧
    (literalReading true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 10 = ["ממש", "סלקא", "דעתך", "רבי", "אליעזר", "לית", "ליה", "ככל", "הני", "תנאי"]) ∧
    (literalReading true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnEyeForAnEyeNotLiterally
