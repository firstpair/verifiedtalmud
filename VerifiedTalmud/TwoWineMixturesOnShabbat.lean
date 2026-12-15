import VerifiedTalmud.Catalog
/-! 140a:9. Compare only the two preparations as described. Use honey as a textual identifier of the recipe. No general causal rule about honey is implied. -/
namespace Talmud.TwoWineMixturesOnShabbat
open Catalog

def words : List String := ["ועושין", "אנומלין", "בשבת:", "ת\"ר", "עושין", "אנומלין", "בשבת", "ואין", "עושין", "אלונטית", "ואיזו", "היא", "אנומלין", "ואיזו", "היא", "אלונטית", "אנומלין", "יין", "ודבש", "ופלפלין", "אלונטית", "יין", "ישן", "ומים", "צלולין", "ואפרסמון", "דעבדי", "לבי", "מסותא", "למיקר"]

inductive Drink where | anumlin | aluntit deriving DecidableEq
abbrev permitted (d : Drink) := d = .anumlin
abbrev usesHoney (d : Drink) := match d with | .anumlin => true | .aluntit => false

theorem textualCase  :
    ((words.drop 4).take 6 = ["עושין", "אנומלין", "בשבת", "ואין", "עושין", "אלונטית"]) ∧
    (permitted .anumlin ∧ ¬ permitted .aluntit) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Drink) :
    ((words.drop 16).take 4 = ["אנומלין", "יין", "ודבש", "ופלפלין"] ∧
     (words.drop 20).take 6 = ["אלונטית", "יין", "ישן", "ומים", "צלולין", "ואפרסמון"]) ∧
    (permitted d ↔ usesHoney d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoWineMixturesOnShabbat
