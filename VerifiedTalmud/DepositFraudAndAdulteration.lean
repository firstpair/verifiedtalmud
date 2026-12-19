import VerifiedTalmud.Catalog
/-! 94b:7. In Rabbi Yosei’s proposal to hold the disputed deposits until Elijah comes, either claimant might be the liar. Map each assignment to whether at least one lies. Allow both deliberate mixing and accidental contamination. Even one possibility without fraud defeats the common premise, without deciding liability for the excess. -/
namespace Talmud.DepositFraudAndAdulteration
open Catalog

def words : List String := ["הכי", "השתא", "התם", "ודאי", "איכא", "רמאי", "הכא", "מי", "יימר", "דערובי", "עריב"]

def context94bp6 : List String := ["ת\"ש", "מסיפא", "א\"ר", "יוסי", "א\"כ", "מה", "הפסיד", "הרמאי", "אלא", "הכל", "יהא", "מונח", "עד", "שיבא", "אליהו"]
def certainCheat (possible : List Bool) := !possible.isEmpty && possible.all id
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context94bp6.drop 2).take 2 = ["א\"ר", "יוסי"]) else
  if p = «elijah» then decide ((context94bp6.drop 12).take 3 = ["עד", "שיבא", "אליהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 2).take 4 = ["התם", "ודאי", "איכא", "רמאי"]) ∧
    (certainCheat [(true || false),(false || true)] = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 6).take 5 = ["הכא", "מי", "יימר", "דערובי", "עריב"]) ∧
    (certainCheat [true,false] = false ∧ certainCheat [true] = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DepositFraudAndAdulteration
