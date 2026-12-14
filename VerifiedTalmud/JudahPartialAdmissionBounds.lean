import VerifiedTalmud.Catalog
/-! 44b:10. Count whole vessels and impose Rabbi Yehuda’s additional requirement. Some strict partial admission exists exactly from two vessels onward. A claim of two forces any positive strict partial admission to be one. -/
namespace Talmud.JudahPartialAdmissionBounds
open Catalog

def words : List String := ["נגזל", "כיצד", "היו", "מעידין", "אותו", "שנכנס", "לביתו", "למשכנו", "שלא", "ברשות", "הוא", "אומר", "כליי", "נטלת", "והוא", "אומר", "לא", "נטלתי", "הוא", "נשבע", "ונוטל", "רבי", "יהודה", "אומר", "עד", "שתהא", "שם", "מקצת", "הודאה", "כיצד", "אמר", "לו", "שני", "כלים", "נטלת", "והוא", "אומר", "לא", "נטלתי", "אלא", "אחד"]

def partialAdmission (claimed admitted : Nat) := 0 < admitted ∧ admitted < claimed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 22).take 1 = ["יהודה"]) else
  false

theorem textualCase (c : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 8 = ["רבי", "יהודה", "אומר", "עד", "שתהא", "שם", "מקצת", "הודאה"] ∧
     (words.drop 32).take 3 = ["שני", "כלים", "נטלת"]) ∧
    ((∃ a, partialAdmission c a) ↔ 2 ≤ c) := by
  refine ⟨by decide, ?_⟩
  unfold partialAdmission
  constructor
  · rintro ⟨a,h,k⟩
    omega
  · intro h
    exact ⟨1, by omega⟩

theorem consequence (a : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 35).take 6 = ["והוא", "אומר", "לא", "נטלתי", "אלא", "אחד"]) ∧
    (partialAdmission 2 a ↔ a = 1) := by
  refine ⟨by decide, ?_⟩
  unfold partialAdmission
  omega

end Talmud.JudahPartialAdmissionBounds
