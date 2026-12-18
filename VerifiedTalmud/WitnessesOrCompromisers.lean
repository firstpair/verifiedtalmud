import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 6a:8. In the resolution attributed to Rav Aḥa or alternatively to Rabbi Yeimar, two furnish witnesses. Compare headcounts in the one-mediator reading. The panel of three remains a distinct position even after distinguishing witnessing from mediation. -/
namespace Talmud.WitnessesOrCompromisers
open Catalog

def words : List String := ["לימא", "תלתא", "תנאי", "בפשרה", "דמר", "סבר", "בשלשה", "ומר", "סבר", "בשנים", "ומר", "סבר", "ביחיד", "אמר", "רב", "אחא", "בריה", "דרב", "איקא", "ואיתימא", "רבי", "יימר", "בר", "שלמיא", "מאן", "דאמר", "תרי", "אפילו", "חד", "נמי", "והאי", "דקאמר", "תרי", "כי", "היכי", "דליהוו", "עליה", "סהדי"]

def sufficient (needWitnesses : Bool) (n : Nat) := 1 ≤ n ∧ (if needWitnesses then 2 else 1) ≤ n

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 14).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-yeimar-b-shelemya» then decide ((words.drop 20).take 4 = ["רבי", "יימר", "בר", "שלמיא"]) else
  false

theorem textualCase (n : Nat) :
    (participant «rav-yeimar-b-shelemya» = true) ∧
    ((inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 24).take 6 = ["מאן", "דאמר", "תרי", "אפילו", "חד", "נמי"] ∧
     (words.drop 33).take 5 = ["כי", "היכי", "דליהוו", "עליה", "סהדי"]) ∧
    ((sufficient false n ∧ ¬ sufficient true n) ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold sufficient
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

theorem consequence (n : Nat) :
    (participant «rav-yeimar-b-shelemya» = true) ∧
    ((inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 6).take 1 = ["בשלשה"] ∧
     (words.drop 9).take 1 = ["בשנים"] ∧
     (words.drop 12).take 1 = ["ביחיד"]) ∧
    ((sufficient true n ∧ n < 3) ↔ n = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold sufficient
  simp only [↓reduceIte]
  omega

end Talmud.WitnessesOrCompromisers
