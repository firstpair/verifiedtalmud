import VerifiedTalmud.Catalog
/-! 70b:3. For this guaranteed livestock investment first use risk alone as the test of an outside interest. Abaye’s comparison at 70b:4 varies who bears unavoidable loss and depreciation. Rava at 70b:7 retains the recipient’s risk yet allows the gentile creditor to seize offspring if payment and the dam are unavailable. Model that security interest as an independent ground. -/
namespace Talmud.TheRecipientsRiskAndTheFirstborn
open Catalog

def words : List String := ["גמ׳", "למימרא", "דברשותא", "דמקבל", "קיימא", "ורמינהו", "המקבל", "צאן", "ברזל", "מן", "הנכרים", "ולדות", "פטורין", "מן", "הבכורה"]

def context70bp4 : List String := ["אמר", "אביי", "לא", "קשיא", "הא", "דמקבל", "עליה", "אונסא", "וזולא", "הא", "דלא", "קביל", "עליה", "אונסא", "וזולא"]
def context70bp7 : List String := ["אלא", "אמר", "רבא", "אידי", "ואידי", "דלא", "קביל", "עליה", "מרה", "אונסא", "וזולא", "וגבי", "בכורות", "היינו", "טעם", "דולדות", "פטורין", "מן", "הבכורה", "כיון", "דאי", "לא", "יהיב", "זוזי", "אתי", "נכרי", "תפיס", "לה", "לבהמה", "ואי", "לא", "משכח", "לה", "לבהמה", "תפיס", "להו", "לולדות", "והוי", "ליה", "יד", "נכרי", "באמצע"]
def recipient (ownerRisks : Bool) := !ownerRisks
def exempt (ownerRisks recourse : Bool) := ownerRisks || recourse
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context70bp4.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((context70bp7.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (risks : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 4 = ["למימרא", "דברשותא", "דמקבל", "קיימא"] ∧
     (words.drop 6).take 9 = ["המקבל", "צאן", "ברזל", "מן", "הנכרים", "ולדות", "פטורין", "מן", "הבכורה"]) ∧
    (((context70bp4.drop 4).take 5 = ["הא", "דמקבל", "עליה", "אונסא", "וזולא"]) ∧ (recipient risks ≠ exempt risks false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases risks <;> decide

theorem consequence (risks security : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 3 = ["דברשותא", "דמקבל", "קיימא"] ∧
     (words.drop 11).take 4 = ["ולדות", "פטורין", "מן", "הבכורה"]) ∧
    (((context70bp7.drop 34).take 8 = ["תפיס", "להו", "לולדות", "והוי", "ליה", "יד", "נכרי", "באמצע"]) ∧ ((recipient risks && exempt risks security) = true ↔ risks = false ∧ security = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases risks <;> cases security <;> decide

end Talmud.TheRecipientsRiskAndTheFirstborn
