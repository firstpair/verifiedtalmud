import VerifiedTalmud.Catalog
/-! 67a:1–2. Rabbi Eliezer cites most sacred offerings slaughtered in the south as lesser offerings: misuse still applies. The first flag selects his view, the second a change to something wholly permitted. The lesser offerings still contain forbidden parts, but a burnt offering renamed as something wholly permitted loses misuse on his view. -/
namespace Talmud.BurntOfferingRenamedAsWhollyPermitted
open Catalog

def paragraph1 : List String := ["אמר", "לו", "ר'", "אליעזר", "והרי", "קדשי", "קדשים", "ששחטן", "בדרום", "ושחטן", "לשם", "קדשים", "קלים", "יוכיחו", "שכן", "שינה", "את", "שמם", "לדבר", "שאין", "בו", "מעילה", "ומועלין", "בהן", "אף", "אתה", "אל", "תתמה", "על", "העולה", "אע\"פ", "ששינה", "שמה", "לדבר", "שאין", "בו", "מעילה", "שימעלו", "בה"]
def paragraph2 : List String := ["אמר", "לו", "ר'", "יהושע", "לא", "אם", "אמרת", "בקדשי", "קדשים", "ששחטן", "בדרום", "ושחטן", "לשם", "קדשים", "קלים", "שכן", "שינה", "את", "שמם", "לדבר", "שיש", "בו", "איסור", "והיתר", "תאמר", "בעולה", "ששינה", "את", "שמה", "לדבר", "שכולו", "היתר:"]

def words : List String := paragraph1 ++ paragraph2
abbrev meilah (eliezerView changedToWhollyPermitted : Bool) := eliezerView || !changedToWhollyPermitted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 1 = ["אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 42).take 1 = ["יהושע"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 14).take 10 = ["שכן", "שינה", "את", "שמם", "לדבר", "שאין", "בו", "מעילה", "ומועלין", "בהן"]) ∧
    (meilah true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 63).take 8 = ["תאמר", "בעולה", "ששינה", "את", "שמה", "לדבר", "שכולו", "היתר:"]) ∧
    (meilah false true = false ∧ meilah e false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BurntOfferingRenamedAsWhollyPermitted
