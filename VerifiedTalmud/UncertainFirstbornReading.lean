import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 42a:11-12. Rabbi Shimon ben Yehuda reports Rabbi Shimon’s exclusion and the Gemara tests whether dropping one category would collapse the distinction.
MODEL: Track explicit exclusion of a tumtum and the rival treatment as sacred in doubt as jointly needed to distinguish the readings in the proposed comparison. The argument continues elsewhere.
-/
namespace Talmud.UncertainFirstbornReading
open Catalog

def test (v w : Person) (e t : Prop) := v=«rabbi-shimon-b-yehudah» ∧ w=«shimon-bar-yochai» ∧ (e ∧ t)

def attribution11 : List String := ["לימא", "כתנאי", "רבי", "אילעאי", "אומר", "משום", "ר'", "ישמעאל", "אנדרוגינוס", "בכור", "הוא", "ומומו", "עמו", "וחכמים", "אומרים", "אין", "קדושה", "חלה", "עליו", "ר\"ש", "בן", "יהודה", "אומר", "משום", "ר\"ש", "הרי", "הוא", "אומר", "הזכר", "וכל", "מקום", "שנאמר", "זכר", "אינו", "אלא", "להוציא", "טומטום", "ואנדרוגינוס"]

def participant (p : Person) : Bool :=
  if p = «rabbi-ilai-(i)» then decide ((attribution11.drop 2).take 3 = ["רבי", "אילעאי", "אומר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution11.drop 5).take 3 = ["משום", "ר'", "ישמעאל"]) else
  false

theorem criterion (e t : Prop) :
    (participant «rabbi-ilai-(i)» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    (¬test «rabbi-shimon-b-yehudah» «shimon-bar-yochai» e t ∧ test «rabbi-shimon-b-yehudah» «shimon-bar-yochai» True t ↔ ¬e ∧ t) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-shimon-b-yehudah»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (e t : Prop) :
    (participant «rabbi-ilai-(i)» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    ((test «rabbi-shimon-b-yehudah» «shimon-bar-yochai» e t ↔ test «rabbi-shimon-b-yehudah» «shimon-bar-yochai» e (¬t)) ↔ ¬e) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-shimon-b-yehudah»,«shimon-bar-yochai»] at * <;> grind

end Talmud.UncertainFirstbornReading
