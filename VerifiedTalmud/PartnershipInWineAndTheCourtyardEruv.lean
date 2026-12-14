import VerifiedTalmud.Catalog
/-! 71b:3. The first flag marks his view, the second that the alleyways were merged by a shared item. He requires an eiruv for the courtyards in any case; the Rabbis rely on the merging. ר"א בן תדאי is linked to rebbi-eleazar-b-thaddeus, the only catalog entry with that patronymic; the English reads Eliezer. Even when the partnership with both courtyards is in wine, he still requires an eiruv. -/
namespace Talmud.PartnershipInWineAndTheCourtyardEruv
open Catalog

def words : List String := ["תניא", "ר\"א", "בן", "תדאי", "אומר", "אחד", "זה", "ואחד", "זה", "צריכין", "לערב", "ואפילו", "לזה", "ביין", "ולזה", "ביין"]

abbrev needsEruv (eliezer : Bool) (merged : Bool) : Bool := eliezer || !merged

def inPassage (p : Person) : Bool :=
  if p = «rebbi-eleazar-b-thaddeus» then decide ((words.drop 1).take 3 = ["ר\"א", "בן", "תדאי"]) else
  false

theorem textualCase (e m : Bool) :
    (inPassage «rebbi-eleazar-b-thaddeus» = true ∧
     (words.drop 5).take 6 = ["אחד", "זה", "ואחד", "זה", "צריכין", "לערב"]) ∧
    (needsEruv e m = true ↔ (e = true ∨ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases m <;> decide

theorem consequence  :
    (inPassage «rebbi-eleazar-b-thaddeus» = true ∧
     (words.drop 11).take 5 = ["ואפילו", "לזה", "ביין", "ולזה", "ביין"]) ∧
    (needsEruv true true = true ∧ needsEruv false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartnershipInWineAndTheCourtyardEruv
