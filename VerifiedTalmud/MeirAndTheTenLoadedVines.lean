import VerifiedTalmud.Catalog
/-! 39a:9. With the claim fixed at ten vines, a partial admission leaves exactly as many in dispute as it concedes only at five. The five-vine admission is partial and the disputed remainder positive for any claim above five. The stated example is therefore outside both total denial and total admission. -/
namespace Talmud.MeirAndTheTenLoadedVines
open Catalog

def words : List String := ["לימא", "הני", "תנאי", "כהני", "תנאי", "דתנן", "ר\"מ", "אומר", "יש", "דברים", "שהם", "כקרקע", "ואינן", "כקרקע", "ואין", "חכמים", "מודים", "לו", "כיצד", "עשר", "גפנים", "טעונות", "מסרתי", "לך", "והלה", "אומר", "אינן", "אלא", "חמש", "ר\"מ", "מחייב", "וחכמים", "אומרים", "כל", "המחובר", "לקרקע", "הרי", "הוא", "כקרקע"]

def partialAdmission (claimed admitted : Nat) := 0 < admitted ∧ admitted < claimed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 6).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 5 = ["עשר", "גפנים", "טעונות", "מסרתי", "לך"] ∧
     (words.drop 26).take 3 = ["אינן", "אלא", "חמש"]) ∧
    (partialAdmission 10 n ∧ 10-n = n ↔ n = 5) := by
  refine ⟨by decide, ?_⟩
  unfold partialAdmission
  omega

theorem consequence (c : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 29).take 2 = ["ר\"מ", "מחייב"] ∧
     (words.drop 33).take 6 = ["כל", "המחובר", "לקרקע", "הרי", "הוא", "כקרקע"]) ∧
    (partialAdmission c 5 ↔ 0 < c-5 ∧ c-5 < c) := by
  refine ⟨by decide, ?_⟩
  unfold partialAdmission
  omega

end Talmud.MeirAndTheTenLoadedVines
