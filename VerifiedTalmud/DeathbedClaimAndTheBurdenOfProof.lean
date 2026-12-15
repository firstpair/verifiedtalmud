import VerifiedTalmud.Catalog
/-! 153a:11–12. The flags mark Rabbi Meir’s view (ר״מ) and that the giver still holds the property. Rabbi Meir: the giver must bring proof. The Rabbis: the one who takes from another bears the proof, so if the giver holds the property the recipients must prove. The flags mark the clause “when he was sick and lying in his bed” and the clause “and from his sickness he departed to his eternal home”. The deed had the first but not the second, so its formula was incomplete. -/
namespace Talmud.DeathbedClaimAndTheBurdenOfProof
open Catalog

def paragraph11 : List String := ["מתני׳", "לא", "כתב", "בה", "שכיב", "מרע", "הוא", "אומר", "שכיב", "מרע", "הייתי", "והן", "אומרים", "בריא", "היית", "צריך", "להביא", "ראיה", "ששכיב", "מרע", "היה", "דברי", "ר\"מ", "וחכ\"א", "המוציא", "מחברו", "עליו", "הראיה:"]
def paragraph12 : List String := ["גמ׳", "ההוא", "מתנתא", "דהוה", "כתב", "בה", "כד", "הוה", "קציר", "ורמי", "בערסיה", "ולא", "כתב", "בה", "ומגו", "מרעיה", "איפטר", "לבית", "עולמיה"]

def words : List String := paragraph11 ++ paragraph12
abbrev giverProves (meirView giverHolds : Bool) : Bool := meirView || !giverHolds
abbrev fullFormula (sickInBed departed : Bool) : Bool := sickInBed && departed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 22).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 6 = ["צריך", "להביא", "ראיה", "ששכיב", "מרע", "היה"]) ∧
    (giverProves true h = true ∧ giverProves false true = false ∧ giverProves false false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 34).take 5 = ["כד", "הוה", "קציר", "ורמי", "בערסיה"]) ∧
    (fullFormula true false = false ∧ fullFormula true true = true ∧ fullFormula false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DeathbedClaimAndTheBurdenOfProof
