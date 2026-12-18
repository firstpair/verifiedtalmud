import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EglonInference
open Catalog
set_option autoImplicit false

/- Rows mark hearer status, columns mark explicitness. Model the normative
    bridge from precedent as a premise, rather than deriving duty from conduct. -/
def precedent (messenger king : Person) (R : Bool → Bool → Prop) :=
  messenger = «ehud» ∧ king = «eglon» ∧ R false false

def hearer (R : Bool → Bool → Prop) := ∀ n, R false n → R true n
def wording (R : Bool → Bool → Prop) := ∀ h, R h false → R h true

def attribution12 : List String := ["עומדין", "מנלן", "א\"ר", "יצחק", "בר", "אמי", "דאמר", "קרא", "(שופטים", "ג,", "כ)", "ואהוד", "בא", "אליו", "והוא", "יושב", "בעליית", "המקרה", "אשר", "לו", "לבדו", "ויאמר", "אהוד", "דבר", "אלהים", "לי", "אליך", "ויקם", "מעל", "הכסא", "והלא", "דברים", "קל", "וחומר", "ומה", "עגלון", "מלך", "מואב", "שהוא", "נכרי", "ולא", "ידע", "אלא", "בכינוי", "עמד", "ישראל", "ושם", "המפורש", "על", "אחת", "כמה", "וכמה"]

def participant (p : Person) : Bool :=
  if p = «rav-yitzhak-b-ami» then decide ((attribution12.drop 3).take 3 = ["יצחק", "בר", "אמי"]) else
  false

theorem stronger (R : Bool → Bool → Prop)
    (h : precedent «ehud» «eglon» R) (x : hearer R) (y : wording R) :
    (participant «rav-yitzhak-b-ami» = true) ∧
    (R true true) := by
  refine ⟨by decide, ?_⟩
  exact x true (y false h.2.2)

theorem missing_hearer :
    (participant «rav-yitzhak-b-ami» = true) ∧
    (∃ R, precedent «ehud» «eglon» R ∧ wording R ∧ ¬R true true) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun h _ => h = false,⟨rfl,rfl,rfl⟩,fun _ e => e,by decide⟩

theorem missing_wording :
    (participant «rav-yitzhak-b-ami» = true) ∧
    (∃ R, precedent «ehud» «eglon» R ∧ hearer R ∧ ¬R true true) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun _ n => n = false,⟨rfl,rfl,rfl⟩,fun _ e => e,by decide⟩

end Talmud.EglonInference
