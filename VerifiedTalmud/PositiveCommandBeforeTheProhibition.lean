import VerifiedTalmud.Catalog
/-! 14b:16. Rabba bar bar Ḥana reports the rule for a violated prohibition preceded by a positive command. Use distinct positions for the commands and hold other conditions fixed. Reversal loses the premise of precedence. This does not determine liability by another rule. -/
namespace Talmud.PositiveCommandBeforeTheProhibition
open Catalog

def words : List String := ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "כל", "לא", "תעשה", "שקדמו", "עשה", "לוקין", "עליו"]

abbrev prior (positive negative : Nat) := positive < negative

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (p n : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 7 = ["כל", "לא", "תעשה", "שקדמו", "עשה", "לוקין", "עליו"]) ∧
    (prior p (p + n + 1)) := by
  refine ⟨by decide, ?_⟩
  unfold prior; omega

theorem consequence (p q : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 2 = ["שקדמו", "עשה"]) ∧
    (prior p q → ¬ prior q p) := by
  refine ⟨by decide, ?_⟩
  unfold prior; omega

end Talmud.PositiveCommandBeforeTheProhibition
