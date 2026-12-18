import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PersonalChoiceCondition
open Catalog

/- SOURCE: Kiddushin 81b:15.
MODELING: Take the report in Rav's or Rabbi Elazar's name as two necessary conditions on a father's arranging a betrothal. Choice concerns the named individual. No sufficiency for legal validity is asserted. -/

def condition (mature : Prop) (chooses : Prop) (arranged : Prop) := arranged → mature ∧ chooses

def ageOnly (mature : Prop) (arranged : Prop) := arranged → mature

def attribution15 : List String := ["רב", "אחא", "בר", "אבא", "איקלע", "לבי", "רב", "חסדא", "חתניה", "שקליה", "לבת", "ברתיה", "אותבוה", "בכנפיה", "אמר", "ליה", "לא", "סבר", "לה", "מר", "דמקדשא", "אמר", "ליה", "עברת", "לך", "אדרב", "דאמר", "רב", "יהודה", "אמר", "רב", "ואיתימא", "רבי", "אלעזר", "אסור", "לאדם", "שיקדש", "את", "בתו", "כשהיא", "קטנה", "עד", "שתגדיל", "ותאמר", "בפלוני", "אני", "רוצה", "מר", "נמי", "עבר", "ליה", "אדשמואל", "דאמר", "שמואל", "אין", "משתמשים", "באשה", "אמר", "ליה", "אנא", "כאידך", "דשמואל", "סבירא", "לי", "דאמר", "שמואל"]

def participant (p : Person) : Bool :=
  if p = «rav-aha-b-abba» then decide ((attribution15.drop 0).take 4 = ["רב", "אחא", "בר", "אבא"]) else
  if p = «rav-chisda» then decide ((attribution15.drop 6).take 2 = ["רב", "חסדא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution15.drop 27).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution15.drop 29).take 3 = ["אמר", "רב", "ואיתימא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution15.drop 32).take 2 = ["רבי", "אלעזר"]) else
  if p = «shmuel-(amora)» then decide ((attribution15.drop 52).take 3 = ["דאמר", "שמואל", "אין"]) else
  false

theorem missingAssent (mature : Prop) (chooses : Prop) (arranged : Prop) : (participant «rav-aha-b-abba» = true ∧
     participant «rav-chisda» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (ageOnly mature arranged ∧ ¬condition mature chooses arranged ↔ arranged ∧ mature ∧ ¬chooses) := by
  refine ⟨by decide, ?_⟩
  unfold condition ageOnly at *
  grind

theorem jointPrerequisite (mature : Prop) (chooses : Prop) : (participant «rav-aha-b-abba» = true ∧
     participant «rav-chisda» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (condition mature chooses True ∧ condition mature chooses False ↔ mature ∧ chooses) := by
  refine ⟨by decide, ?_⟩
  unfold condition at *
  grind

end Talmud.PersonalChoiceCondition
