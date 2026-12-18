import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ReadingAndTeaching
open Catalog

/- SOURCE: Sotah 22a:4.
MODELING: Meir’s full daily Shema with blessings and the separate teaching criterion of Jonathan son of Yosef. -/

def reading (p : Person) (morning : Prop) (evening : Prop) := p=«rabbi-meir» ∧ ¬(morning ∧ evening)

def teaching (sons : Prop) (teach : Prop) := sons ∧ ¬teach

def attribution4 : List String := ["ת\"ר", "איזהו", "ע\"ה", "כל", "שאינו", "קורא", "ק\"ש", "שחרית", "וערבית", "בברכותיה", "דברי", "ר'", "מאיר", "וחכ\"א", "כל", "שאינו", "מניח", "תפילין", "בן", "עזאי", "אומר", "כל", "שאין", "לו", "ציצית", "בבגדו", "ר'", "יונתן", "בן", "יוסף", "אמר", "כל", "שיש", "לו", "בנים", "ואינו", "מגדלן", "ללמוד", "תורה", "אחרים", "אומרים", "אפילו", "קורא", "ושונה", "ולא", "שימש", "ת\"ח", "זהו", "ע\"ה"]

def participant (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((attribution4.drop 18).take 2 = ["בן", "עזאי"]) else
  if p = «rabbi-yonatan-b-yosef» then decide ((attribution4.drop 27).take 3 = ["יונתן", "בן", "יוסף"]) else
  false

theorem dailyGap (morning : Prop) (evening : Prop) : (participant «shimon-b-azzai» = true ∧
     participant «rabbi-yonatan-b-yosef» = true) ∧
    (morning → (reading «rabbi-meir» morning evening ↔ ¬evening)) := by
  refine ⟨by decide, ?_⟩
  unfold reading at *
  grind

theorem distinctScope (morning : Prop) (evening : Prop) (sons : Prop) (teach : Prop) : (participant «shimon-b-azzai» = true ∧
     participant «rabbi-yonatan-b-yosef» = true) ∧
    (¬sons → ¬teaching sons teach ∧ (reading «rabbi-meir» morning evening ↔ (¬morning ∨ ¬evening))) := by
  refine ⟨by decide, ?_⟩
  unfold reading teaching at *
  grind

end Talmud.ReadingAndTeaching
