import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 35a:3. Rabbi Shmuel bar Nahmani transmits in Rabbi Yonatan’s name that song is restricted to wine.
MODEL: Combine that necessary condition with the proposed equivalence of song and redemption. No converse from wine to song is assumed.
-/
namespace Talmud.SongRedemptionRestriction
open Catalog

def test (v : Person) (w s r : Prop) := v=«rabbi-shmuel-b-nahmani» ∧ (((s → w) ∧ (s ↔ r)))

def attribution3 : List String := ["והאי", "קדש", "הלולים", "להכי", "הוא", "דאתא", "האי", "מיבעי", "ליה", "חד", "דאמר", "רחמנא", "אחליה", "והדר", "אכליה", "ואידך", "דבר", "הטעון", "שירה", "טעון", "חלול", "ושאינו", "טעון", "שירה", "אין", "טעון", "חלול", "וכדר'", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "דאמר", "ר'", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "מנין", "שאין", "אומרים", "שירה", "אלא", "על", "היין", "שנאמר", "(שופטים", "ט,", "יג)", "ותאמר", "להם", "הגפן", "החדלתי", "את", "תירושי", "המשמח", "אלהים", "ואנשים", "אם", "אנשים", "משמח", "אלהים", "במה", "משמח", "מכאן", "שאין", "אומרים", "שירה", "אלא", "על", "היין"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((attribution3.drop 31).take 3 = ["א\"ר", "יונתן", "דאמר"]) else
  false

theorem criterion (w r : Prop) :
    (participant «rabbi-yonatan» = true) ∧
    ((∃ s : Prop, test «rabbi-shmuel-b-nahmani» w s r) ↔ (r → w)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨z,h⟩
    simp [test] at * <;> grind
  · intro h
    refine ⟨r,?_⟩
    simp [test] at * <;> grind

theorem boundary (w : Prop) :
    (participant «rabbi-yonatan» = true) ∧
    ((∃ r : Prop, test «rabbi-shmuel-b-nahmani» w False r ∧ ¬(w → r)) ↔ w) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨z,h⟩
    simp [test] at * <;> grind
  · intro h
    refine ⟨False,?_⟩
    simp [test] at * <;> grind

end Talmud.SongRedemptionRestriction
