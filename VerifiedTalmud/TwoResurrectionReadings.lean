import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TwoResurrectionReadings
open Catalog

/- SOURCE: Pesachim 68a:12–14.
MODELING: Compare the two cited exegetical paths to a shared conclusion. Premises denote accepting each textual analogy, not actual effects of a staff. -/

def pasture (p : Person) (grazing : Prop) (future : Prop) := p=rav ∧ (grazing → future)

def rod (p : Person) (staff : Prop) (future : Prop) := p=«rabbi-yonatan-reported-by-shmuel-bar-nahmani» ∧ (staff → future)

def attribution12 : List String := ["אלא", "אמר", "רבא", "כדרב", "חננאל", "אמר", "רב", "דאמר", "רב", "חננאל", "אמר", "רב", "עתידין", "צדיקים", "שיחיו", "את", "המתים", "כתיב", "הכא", "ורעו", "כבשים", "כדברם", "וכתיב", "התם", "(מיכה", "ז,", "יד)", "ירעו", "בשן", "וגלעד", "כימי", "עולם"]
def attribution13 : List String := ["בשן", "זה", "אלישע", "הבא", "מן", "הבשן", "שנאמר", "(דברי", "הימים", "א", "ה,", "יב)", "ויעני", "ושפט", "בבשן", "וכתיב", "(מלכים", "ב", "ג,", "יא)", "פה", "אלישע", "בן", "שפט", "אשר", "יצק", "מים", "על", "ידי", "אליהו", "גלעד", "זה", "אליהו", "שנאמר", "(מלכים", "א", "יז,", "יג)", "ויאמר", "אליהו", "התשבי", "מתושבי", "גלעד", "וגו'"]
def attribution14 : List String := ["אמר", "ר'", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "עתידים", "צדיקים", "שיחיו", "מתים", "שנאמר", "(זכריה", "ח,", "ד)", "עוד", "ישבו", "זקנים", "וזקנות", "ברחבות", "ירושלם", "ואיש", "משענתו", "בידו", "מרוב", "ימים", "וכתיב", "(מלכים", "ב", "ד,", "כט)", "ושמת", "משענתי", "על", "פני", "הנער"]

def participant (p : Person) : Bool :=
  if p = «rav-chananel» then decide ((attribution12.drop 8).take 2 = ["רב", "חננאל"]) else
  if p = «rava» then decide ((attribution12.drop 2).take 1 = ["רבא"]) else
  if p = «micah» then decide ((attribution12.drop 24).take 1 = ["(מיכה"]) else
  if p = «elisha» then decide ((attribution13.drop 1).take 2 = ["זה", "אלישע"]) else
  if p = «elijah» then decide ((attribution13.drop 31).take 2 = ["זה", "אליהו"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((attribution14.drop 2).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «zechariah» then decide ((attribution14.drop 12).take 1 = ["(זכריה"]) else
  false

theorem eitherPath (grazing : Prop) (staff : Prop) (future : Prop) : (participant «rav-chananel» = true ∧
     participant «rava» = true ∧
     participant «micah» = true ∧
     participant «elisha» = true ∧
     participant «elijah» = true ∧
     participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «zechariah» = true) ∧
    (pasture rav grazing future → rod «rabbi-yonatan-reported-by-shmuel-bar-nahmani» staff future → grazing ∨ staff → future) := by
  refine ⟨by decide, ?_⟩
  unfold pasture rod at *
  grind

theorem evidenceSeparation (grazing : Prop) (staff : Prop) (future : Prop) : (participant «rav-chananel» = true ∧
     participant «rava» = true ∧
     participant «micah» = true ∧
     participant «elisha» = true ∧
     participant «elijah» = true ∧
     participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «zechariah» = true) ∧
    (¬future → ((pasture rav grazing future ↔ rod «rabbi-yonatan-reported-by-shmuel-bar-nahmani» staff future) ↔ (grazing ↔ staff))) := by
  refine ⟨by decide, ?_⟩
  unfold pasture rod at *
  grind

end Talmud.TwoResurrectionReadings
