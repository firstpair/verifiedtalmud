import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 81b:4-8. The ordinary-day clause challenges Rav Huna’s pulling explanation. Rabbi Shmuel bar Yitzḥak proposes acquisition by a third party.
MODEL: Compare the hypotheses for an absent buyer, treating special dates as beneficial. Buyer risk stands for effective acquisition.
-/
namespace Talmud.PurchaseRisk
open Catalog

def test (v : Person) (special : Prop) := v=«rav-huna» ∨ special

def attribution4 : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבהו", "עשאו", "ר\"א", "כד'", "פרקים", "בשנה", "דתנן", "בד'", "פרקים", "אלו", "משחיטין", "את", "הטבח", "בעל", "כרחו", "אפילו", "שור", "שוה", "אלף", "דינר", "ואין", "ללוקח", "אלא", "דינר", "אחד", "כופין", "אותו", "לשחוט"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution4.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rabba-bar-abbahu-eruvin» then decide ((attribution4.drop 4).take 3 = ["רבה", "בר", "אבהו"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution4.drop 8).take 1 = ["ר\"א"]) else
  false

theorem diagnosis (s : Prop) :
    (participant «rav-nachman-b-yaakov» = true ∧
     participant «rabba-bar-abbahu-eruvin» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((test «rav-huna» s ∧ ¬test «rabbi-shmuel-b-yitzhak» s) ↔ ¬s) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-huna»,«rabbi-shmuel-b-yitzhak»] at * <;> grind

theorem contrast (a b : Prop) :
    (participant «rav-nachman-b-yaakov» = true ∧
     participant «rabba-bar-abbahu-eruvin» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((test «rabbi-shmuel-b-yitzhak» a ∧ ¬test «rabbi-shmuel-b-yitzhak» b ∧ (test «rav-huna» a ↔ test «rav-huna» b)) ↔ a ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-huna»,«rabbi-shmuel-b-yitzhak»] at * <;> grind

end Talmud.PurchaseRisk
