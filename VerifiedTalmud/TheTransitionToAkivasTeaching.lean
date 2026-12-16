import VerifiedTalmud.Catalog
/-! 17b:19. The two words marking the arrival precede Rabbi Akiva’s abbreviation. The teaching verb immediately follows it. Only the verb follows the abbreviated name. No answer to the preceding discussion is attributed here. -/
namespace Talmud.TheTransitionToAkivasTeaching
open Catalog

def words : List String := ["עד", "שבא", "ר\"ע", "ולימד"]

abbrev before109 := words.take 2
abbrev speaker109 := (words.drop 2).take 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["עד", "שבא", "ר\"ע", "ולימד"]) ∧
    (before109 ++ speaker109 ++ [words.getLast!] = words ∧ speaker109.length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 2 = ["ר\"ע", "ולימד"]) ∧
    (words.drop (before109.length + speaker109.length) = [words.getLast!] ∧ words.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTransitionToAkivasTeaching
