import VerifiedTalmud.Catalog
/-! 13a:4. The two statements deny attribution to Rabbi Yishmael and accept the disciple’s ruling. Add the questioner’s inference that lack of attribution implies rejection. -/
namespace Talmud.TheDisciplesRulingAndAttribution
open Catalog

def words : List String := ["הא", "גופה", "קשיא", "אמרת", "לא", "א\"ר", "ישמעאל", "דבר", "זה", "אלמא", "לית", "הלכתא", "כוותיה", "והדר", "אמרת", "הלכה", "כאותו", "תלמיד"]

abbrev report (attributed accepted : Bool) := attributed = false ∧ accepted = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 5).take 2 = ["א\"ר", "ישמעאל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 5 = ["לא", "א\"ר", "ישמעאל", "דבר", "זה"] ∧
     (words.drop 15).take 3 = ["הלכה", "כאותו", "תלמיד"]) ∧
    ((∃ a : Bool, report a r) ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a r : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 9).take 4 = ["אלמא", "לית", "הלכתא", "כוותיה"] ∧
     (words.drop 15).take 3 = ["הלכה", "כאותו", "תלמיד"]) ∧
    (¬ (report a r ∧ (a = false → r = false))) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.TheDisciplesRulingAndAttribution
