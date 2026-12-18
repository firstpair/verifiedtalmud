import VerifiedTalmud.Catalog
/-! 3:1:11. The pair records permission for meat and wine while awaiting burial. The preceding paragraph describes the mourner still responsible for the deceased. Compare a rule restricted to public care with the stated extension. This tests only the two permissions named here. -/
namespace Talmud.EntrustingTheDeceasedToCarriers
open Catalog

def words : List String := ["נִמְסַר", "לָרַבִּים", "אוֹכֵל", "בָּשָׂר", "וְשׁוֹתֶה", "יַיִן.", "נִמְסַר", "לַכַּתָּפִים", "כְּמִי", "שֶׁנִּמְסַר", "לָרַבִּים."]

inductive Care1773 where | family | publicCare | carriers deriving DecidableEq
abbrev handed1773 (c : Care1773) := decide (c ≠ .family)
abbrev meal1773 (c : Care1773) := (handed1773 c, handed1773 c)

theorem textualCase  :
    ((words.drop 0).take 6 = ["נִמְסַר", "לָרַבִּים", "אוֹכֵל", "בָּשָׂר", "וְשׁוֹתֶה", "יַיִן."] ∧
     (words.drop 6).take 5 = ["נִמְסַר", "לַכַּתָּפִים", "כְּמִי", "שֶׁנִּמְסַר", "לָרַבִּים."]) ∧
    (meal1773 .carriers = meal1773 .publicCare ∧ meal1773 .publicCare = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Care1773) :
    ((words.drop 6).take 5 = ["נִמְסַר", "לַכַּתָּפִים", "כְּמִי", "שֶׁנִּמְסַר", "לָרַבִּים."]) ∧
    (handed1773 c ≠ decide (c = .publicCare) ↔ c = .carriers) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.EntrustingTheDeceasedToCarriers
