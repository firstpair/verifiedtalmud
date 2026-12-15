import VerifiedTalmud.Catalog
/-! 46a:2. The first flag marks a vow taken on the public’s consent, the second that dissolving it serves a mitzva. For an optional matter it may not be dissolved. The flags are as before. For a mitzva it may be dissolved, as with the teacher of children whose vow was dissolved because no one as careful could be found. -/
namespace Talmud.VowOnPublicConsentAndTheTeacher
open Catalog

def words : List String := ["אמר", "אמימר", "הלכתא", "אפי'", "למ\"ד", "נדר", "שהודר", "ברבים", "יש", "לו", "הפרה", "על", "דעת", "הרבים", "אין", "לו", "הפרה", "וה\"מ", "לדבר", "הרשות", "אבל", "לדבר", "מצוה", "יש", "לו", "הפרה", "כי", "ההוא", "דמקרי", "דרדקי", "אדריה", "רב", "אחא", "דקא", "פשע", "בינוקי", "ואהדריה", "רבינא", "דלא", "אשכח", "דהוה", "דייק", "כוותיה:"]

abbrev nullifiable (publicConsent forMitzva : Bool) : Bool := !publicConsent || forMitzva

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 0).take 2 = ["אמר", "אמימר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «amemar» = true ∧
     (words.drop 11).take 6 = ["על", "דעת", "הרבים", "אין", "לו", "הפרה"]) ∧
    (nullifiable true false = false ∧ nullifiable false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (p : Bool) :
    (inPassage «amemar» = true ∧
     (words.drop 20).take 6 = ["אבל", "לדבר", "מצוה", "יש", "לו", "הפרה"]) ∧
    (nullifiable p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.VowOnPublicConsentAndTheTeacher
