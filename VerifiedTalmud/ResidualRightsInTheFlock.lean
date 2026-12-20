import VerifiedTalmud.Catalog
/-! 70b:8. In Rava’s example of a guaranteed flock the original owner can reach the offspring if necessary. Model the two alternative sources of recovery upon default. Abaye compares two assignments of loss. Rava can hold the assignment fixed and rely on the non-Jewish owner’s retained right. Test invariance of the exemption under that proposal. -/
namespace Talmud.ResidualRightsInTheFlock
open Catalog

def words : List String := ["וכל", "יד", "נכרי", "באמצע", "פטור", "מן", "הבכורה"]
def context70bp7 : List String := ["אלא", "אמר", "רבא", "אידי", "ואידי", "דלא", "קביל", "עליה", "מרה", "אונסא", "וזולא", "וגבי", "בכורות", "היינו", "טעם", "דולדות", "פטורין", "מן", "הבכורה", "כיון", "דאי", "לא", "יהיב", "זוזי", "אתי", "נכרי", "תפיס", "לה", "לבהמה", "ואי", "לא", "משכח", "לה", "לבהמה", "תפיס", "להו", "לולדות", "והוי", "ליה", "יד", "נכרי", "באמצע"]
def context70bp4 : List String := ["אמר", "אביי", "לא", "קשיא", "הא", "דמקבל", "עליה", "אונסא", "וזולא", "הא", "דלא", "קביל", "עליה", "אונסא", "וזולא"]


def recourse (motherAvailable mayTakeMother mayTakeYoung : Bool) :=
  if motherAvailable then mayTakeMother else mayTakeYoung
def exempt (claimantRight _bearsRisk : Bool) := claimantRight

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context70bp7.drop 0).take 3 = ["אלא", "אמר", "רבא"]) else
  if p = «abaye» then decide ((context70bp4.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem security (mother : Bool) :
    (inPassage «rava» = true ∧
     (context70bp7.drop 29).take 8 = ["ואי", "לא", "משכח", "לה", "לבהמה", "תפיס", "להו", "לולדות"] ∧
     (words.drop 0).take 7 = ["וכל", "יד", "נכרי", "באמצע", "פטור", "מן", "הבכורה"]) ∧
    (recourse mother true true = true ∧ (recourse mother true false ≠ recourse mother true true ↔ mother = false)) := by
  refine ⟨by decide, ?_⟩
  cases mother <;> decide

theorem risk (claim risk : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (context70bp7.drop 29).take 8 = ["ואי", "לא", "משכח", "לה", "לבהמה", "תפיס", "להו", "לולדות"] ∧
     (words.drop 1).take 6 = ["יד", "נכרי", "באמצע", "פטור", "מן", "הבכורה"]) ∧
    (exempt claim false = exempt claim true ∧ exempt true risk ≠ exempt false risk) := by
  refine ⟨by decide, ?_⟩
  cases claim <;> cases risk <;> decide

end Talmud.ResidualRightsInTheFlock
