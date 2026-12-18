import VerifiedTalmud.Catalog
/-! 47b:5. Treat some as at least one in each disjoint class. Rabbi Helbo’s cited reading of Isaiah names the house of Jacob. This count concerns the preliminary instruction only. The question gives the candidate an opportunity to withdraw. Test representation of both classes without adopting the passage’s characterization of converts. -/
namespace Talmud.TwoClassesOfCommandmentsInThePreliminaryNotice
open Catalog

def words : List String := ["אמר", "מר", "גר", "שבא", "להתגייר", "אומרים", "לו", "מה", "ראית", "שבאת", "להתגייר", "ומודיעים", "אותו", "מקצת", "מצות", "קלות", "ומקצת", "מצות", "חמורות", "מ\"ט", "דאי", "פריש", "נפרוש", "דא\"ר", "חלבו", "קשים", "גרים", "לישראל", "כספחת", "דכתיב", "(ישעיהו", "יד,", "א)", "ונלוה", "הגר", "עליהם", "ונספחו", "על", "בית", "יעקב:"]

abbrev notice1606 (light strict : Nat) := 0 < light ∧ 0 < strict

def inPassage (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((words.drop 23).take 2 = ["דא\"ר", "חלבו"]) else
  if p = «isaiah» then decide ((words.drop 30).take 1 = ["(ישעיהו"]) else
  if p = «jacob» then decide ((words.drop 39).take 1 = ["יעקב:"]) else
  false

theorem textualCase (l s : Nat) :
    (inPassage «rabbi-helbo» = true ∧
     inPassage «isaiah» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 11).take 8 = ["ומודיעים", "אותו", "מקצת", "מצות", "קלות", "ומקצת", "מצות", "חמורות"]) ∧
    (notice1606 l s → 2 ≤ l+s) := by
  refine ⟨by decide, ?_⟩
  unfold notice1606
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-helbo» = true ∧
     inPassage «isaiah» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 19).take 4 = ["מ\"ט", "דאי", "פריש", "נפרוש"]) ∧
    (¬ notice1606 n 0 ∧ ¬ notice1606 0 n) := by
  refine ⟨by decide, ?_⟩
  unfold notice1606
  omega

end Talmud.TwoClassesOfCommandmentsInThePreliminaryNotice
