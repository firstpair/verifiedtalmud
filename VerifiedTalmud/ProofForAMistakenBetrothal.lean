import VerifiedTalmud.Catalog
/-! 76b:1–4. The first flag says the party brings proof, the second that he is the claimant. There the father is the claimant and must bring proof to extract money; here the donkey’s owner brings proof only to keep what he holds. Rabbi Abba’s answer follows. The man reclaiming it is the claimant: if he brings proof the betrothal was mistaken he recovers the money, and if not, he does not. -/
namespace Talmud.ProofForAMistakenBetrothal
open Catalog

def paragraph1 : List String := ["כלה", "בבית", "אביה", "מי", "דמי", "התם", "מייתי", "אב", "ראיה", "ומפיק", "הכא", "מייתי", "בעל", "החמור", "ראיה", "ומוקים"]
def paragraph2 : List String := ["א\"ר", "אבא", "כלה", "בבית", "חמיה", "ואכתי", "לא", "דמי", "התם", "בעל", "מייתי", "ראיה", "ומרע", "ליה", "לחזקיה", "דאב", "הכא", "בעל", "החמור", "מייתי", "ראיה", "ומוקים", "חזקיה", "בידיה"]
def paragraph3 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "כלה", "בבית", "אביה", "ולקדושין"]
def paragraph4 : List String := ["ולא", "תימא", "אליבא", "דמ\"ד", "קדושין", "לאו", "לטיבועין", "ניתנו", "אלא", "אפילו", "למ\"ד", "קדושין", "לטיבועין", "ניתנו", "הני", "מילי", "קידושי", "ודאי", "אבל", "קידושי", "טעות", "אי", "מייתי", "ראיה", "אין", "אי", "לא", "לא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev prevails (bringsProof isClaimant : Bool) : Bool := bringsProof || !isClaimant

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 16).take 3 = ["א\"ר", "אבא", "כלה"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 40).take 6 = ["אמר", "רב", "נחמן", "בר", "יצחק", "כלה"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 5).take 5 = ["התם", "מייתי", "אב", "ראיה", "ומפיק"]) ∧
    (prevails true true = true ∧ prevails false true = false ∧ prevails false false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 67).take 10 = ["אבל", "קידושי", "טעות", "אי", "מייתי", "ראיה", "אין", "אי", "לא", "לא"]) ∧
    (prevails b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ProofForAMistakenBetrothal
