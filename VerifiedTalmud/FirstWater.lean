import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FirstWater
open Catalog

/- SOURCE: Jerusalem Talmud Challah 2:1:15.
MODELING: Read the reported challenge as questioning whether mandatory repetition after interruption fits calling the initial act optional. The bridge itself is under discussion. -/

def objection (p : Person) (repeatRequired : Prop) (interrupts : Prop) := p=«rabbi-yaakov-b-acha» ∧ (interrupts → repeatRequired)

def bridge (voluntary : Prop) (repeatRequired : Prop) := repeatRequired → ¬voluntary

def attribution15 : List String := ["תַּנִּי", "הַמַּיִם", "שֶׁלִּפְנֵי", "הַמָּזוֹן", "רְשׁוּת", "וְשֶׁלְּאַחַר", "הַמָּזוֹן", "חוֹבָה.", "אֶלָּא", "שֶׁבָּרִאשוֹנִים", "נוֹטֵל", "וּמַפְסִיק.", "וּבַשְּׁנִיִיִּם", "נוֹטֵל", "וְאֵינוֹ", "מַפְסִיק.", "מַהוּ", "מַפְסִיק.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "אָמַר", "נוֹטֵל", "וְשׁוֹנֶה.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "בָּעֵי", "נוֹטֵל", "וְשׁוֹנֶה", "וְאַתְּ", "אָמַרְתָּ", "רְשׁוּת.", "אִין", "דְּבָעֵי", "מֵימַר", "אַרְבָּעַת", "מִילִין", "וְאַתְּ", "אָמַרְתָּ", "רְשׁוּת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((attribution15.drop 25).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק"]) else
  false

theorem apparentConflict (voluntary : Prop) (repeatRequired : Prop) (interrupts : Prop) : (participant «rabbi-shmuel-b-yitzhak» = true) ∧
    (objection «rabbi-yaakov-b-acha» repeatRequired interrupts → bridge voluntary repeatRequired → interrupts → ¬voluntary) := by
  refine ⟨by decide, ?_⟩
  unfold objection bridge at *
  grind

theorem conditionalRequirement (voluntary : Prop) (interrupts : Prop) : (participant «rabbi-shmuel-b-yitzhak» = true) ∧
    (voluntary → interrupts → objection «rabbi-yaakov-b-acha» True interrupts ∧ ¬bridge voluntary True) := by
  refine ⟨by decide, ?_⟩
  unfold objection bridge at *
  grind

end Talmud.FirstWater
