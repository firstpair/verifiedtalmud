import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 103a:4-6. Rabbi Hiyya bar Yosef explains Rabbi Yehuda’s exclusion through surplus offerings, challenged under individual allocation.
MODEL: Test only whether the community-versus-person rationale supports the exclusion, not whether another rationale could work.
-/
namespace Talmud.SurplusOfferingInterpretation
open Catalog

def test (v w : Person) (s c x : Prop) := v=«rabbi-yehudah-b-ilai» ∧ w=«rav-hiyya-b-yosef» ∧ (s ∧ (c → x) ∧ (x → c))

def attribution4 : List String := ["גמ׳", "ת\"ר", "עולת", "איש", "פרט", "לעולת", "הקדש", "דברי", "ר'", "יהודה", "רבי", "יוסי", "בר'", "יהודה", "אומר", "פרט", "לעולת", "גרים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((attribution4.drop 10).take 4 = ["רבי", "יוסי", "בר'", "יהודה"]) else
  false

theorem criterion (s c : Prop) :
    (participant «rabbi-yose-b-yehudah» = true) ∧
    (test «rabbi-yehudah-b-ilai» «rav-hiyya-b-yosef» s c True ↔ s ∧ c) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«rav-hiyya-b-yosef»] at * <;> grind

theorem boundary (s c x : Prop) (h : test «rabbi-yehudah-b-ilai» «rav-hiyya-b-yosef» s c x) :
    (participant «rabbi-yose-b-yehudah» = true) ∧
    (test «rabbi-yehudah-b-ilai» «rav-hiyya-b-yosef» s (¬c) (¬x) ∧ ¬test «rabbi-yehudah-b-ilai» «rav-hiyya-b-yosef» s (¬c) x) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«rav-hiyya-b-yosef»] at * <;> grind

end Talmud.SurplusOfferingInterpretation
