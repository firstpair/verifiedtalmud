import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 87a:6-7. Rava invokes the school of Rabbi Yishmael on transfer to the husband’s agents ending paternal annulment.
MODEL: Once transferred, a subsequent return does not reopen this power. Test only the exclusion on account of transfer.
-/
namespace Talmud.EndOfPaternalAuthority
open Catalog

def test (v : Person) (transfer returnDay now : Nat) := v=«rava» ∧ transfer≤returnDay ∧ transfer≤now

def attribution6 : List String := ["מתקיף", "לה", "רמי", "בר", "חמא", "אימא", "פרט", "להפרת", "נדרים", "אמר", "רבא", "כבר", "פסקה", "תנא", "דבי", "רבי", "ישמעאל", "דתנא", "דבי", "ר'", "ישמעאל", "(במדבר", "ל,", "י)", "ונדר", "אלמנה", "וגרושה", "יקום", "עליה", "מה", "ת\"ל", "והלא", "מוצאה", "מכלל", "אב", "ומוצאה", "מכלל", "בעל"]

def participant (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((attribution6.drop 2).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution6.drop 14).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem criterion (t r n : Nat) (h : test «rava» t r n) :
    (participant «rami-b-hama» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    (test «rava» t r (max n r) ∧ test «rava» t r (n+r)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (t r n k : Nat) (h : test «rava» t r n) :
    (participant «rami-b-hama» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    (test «rava» (t+k) r n ↔ k≤min (r-t) (n-t)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.EndOfPaternalAuthority
