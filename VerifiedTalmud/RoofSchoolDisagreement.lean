import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 15a:10. Rabbi Yehuda ascribes the roof decree to Shammai’s school alone and Rabbi Meir denies a dispute here.
MODEL: Model the attributed relation between the schools, without inferring the content of a common position from agreement alone.
-/
namespace Talmud.RoofSchoolDisagreement
open Catalog

def test (v : Person) (s h : Prop) := (v=«rabbi-yehudah-b-ilai» ∧ s ∧ ¬h) ∨ (v=«rabbi-meir» ∧ (s ↔ h))

def attribution10 : List String := ["סיפא", "ר'", "יהודה", "(היא)", "דקא", "אמר", "ליה", "לרבי", "מאיר", "אמאי", "קא", "אסרת", "בנסרים", "משום", "גזרת", "תקרה", "האי", "סברא", "לבית", "שמאי", "הוא", "דאית", "להו", "ובית", "הלל", "לא", "גזרי", "אמר", "רבי", "מאיר", "לא", "נחלקו", "ב\"ש", "וב\"ה", "בדבר", "זה"]

def participant (p : Person) : Bool :=
  if p = «shammai» then decide ((attribution10.drop 18).take 2 = ["לבית", "שמאי"]) else
  if p = «hillel» then decide ((attribution10.drop 23).take 2 = ["ובית", "הלל"]) else
  false

theorem criterion (s h : Prop) :
    (participant «shammai» = true ∧
     participant «hillel» = true) ∧
    ((¬test «rabbi-yehudah-b-ilai» s h ∧ ¬test «rabbi-meir» s h) ↔ h ∧ ¬s) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

theorem boundary (s h : Prop) (q : test «rabbi-yehudah-b-ilai» s h) :
    (participant «shammai» = true ∧
     participant «hillel» = true) ∧
    (test «rabbi-meir» s (¬h) ∧ test «rabbi-meir» (¬s) h ∧ ¬test «rabbi-meir» s h) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

end Talmud.RoofSchoolDisagreement
