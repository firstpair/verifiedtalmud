import VerifiedTalmud.Catalog
/-! 43b:8–9. The flags say whether “anything” and “for anyone” are expounded. The Rabbis do not expound “anything” but do expound “for anyone”, and that includes women. The first flag says “anything” is expounded, the second that “for anyone” is free for another lesson. He could take “anything” for women and “for anyone” for a leaven mixture. ר״א is Rabbi Eliezer here, as the English has: he is the one who forbids leaven in a mixture through “anything”. -/
namespace Talmud.KolAndKiKolForLeavenMixtures
open Catalog

def paragraph8 : List String := ["כל", "לא", "דרשי", "כי", "כל", "דרשי"]
def paragraph9 : List String := ["ור\"א", "אימא", "כל", "לרבות", "את", "הנשים", "כי", "כל", "לרבות", "את", "עירובו"]

def words : List String := paragraph8 ++ paragraph9
abbrev womenIncluded (fromKol fromKiKol : Bool) : Bool := fromKol || fromKiKol
abbrev mixtureForbidden (expoundsKol kiKolFree : Bool) : Bool := expoundsKol && kiKolFree

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 1 = ["ור\"א"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 6 = ["כל", "לא", "דרשי", "כי", "כל", "דרשי"]) ∧
    (womenIncluded false k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 10 = ["אימא", "כל", "לרבות", "את", "הנשים", "כי", "כל", "לרבות", "את", "עירובו"]) ∧
    (mixtureForbidden true f = f ∧ mixtureForbidden false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.KolAndKiKolForLeavenMixtures
