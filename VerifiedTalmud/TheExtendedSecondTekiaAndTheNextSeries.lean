import VerifiedTalmud.Catalog
/-! 34a:24. Use unit durations for ordinary tekiot. A single extended second blast has the duration of two but remains one continuous sound. The example ends at the comparison to two. Only the opening of Yohanan’s separate hearing case appears here. -/
namespace Talmud.TheExtendedSecondTekiaAndTheNextSeries
open Catalog

def words : List String := ["תקע", "בראשונה", "ומשך", "בשניה", "כשתים:", "אמר", "רבי", "יוחנן", "שמע"]

abbrev blasts120 (lengths : List Nat) := (lengths.sum,lengths.length)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["תקע", "בראשונה", "ומשך", "בשניה", "כשתים:"]) ∧
    ((blasts120 [1,2]).1 = (blasts120 [1,1,1]).1 ∧ (blasts120 [1,2]).2 + 1 = (blasts120 [1,1,1]).2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 4 = ["אמר", "רבי", "יוחנן", "שמע"]) ∧
    (words.drop 5 = ["אמר","רבי","יוחנן","שמע"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheExtendedSecondTekiaAndTheNextSeries
