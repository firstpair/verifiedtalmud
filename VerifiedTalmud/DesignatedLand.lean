import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DesignatedLand
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 10:1:3.
MODELING: Compare Jeremiah’s distinction with the final inference from Rav that depends on explicit designation. A designation requires land. -/

def first (p : Person) (land : Prop) (remitted : Prop) := p=«rabbi-yirmeyah» ∧ (remitted ↔ ¬land)

def lastRule (p : Person) (land : Prop) (assigned : Prop) (remitted : Prop) := p=rav ∧ (land → (remitted ↔ assigned))

def attribution3 : List String := ["אָמַר", "רִבִּי", "יִרְמְיָה", "בְּשֶׁאֵין", "לוֹ", "קַרְקַע", "הָא", "אִם", "יֵשׁ", "לוֹ", "קַרְקַע", "אֵינוֹ", "מְשַׁמֵּט.", "אָמַר", "רִבִּי", "יוֹסֵי", "אֲפִילוּ", "יֵשׁ", "לוֹ", "קַרְקַע", "מְשַׁמֵּט.", "אַתְיָא", "דְּרִבִּי", "יוֹסֵי", "כְרַב.", "דְּאָמַר", "רִבִּי", "בָּא", "בְשֵׁם", "רַב", "יִיחַד", "לוֹ", "קַרְקַע", "מְשַׁמֵּט.", "לֹא", "אָמְרוּ", "אֶלָּא", "יִיחַד", "לוֹ", "הָא", "אִם", "לֹא", "יִיחַד", "לוֹ", "אֵינוֹ", "מְשַׁמֵּט."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution3.drop 13).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-abba» then decide ((attribution3.drop 26).take 2 = ["רִבִּי", "בָּא"]) else
  false

theorem necessaryAgreement (land : Prop) (assigned : Prop) (remitted : Prop) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-abba» = true) ∧
    (land → (first «rabbi-yirmeyah» land remitted ∧ lastRule rav land assigned remitted ↔ ¬assigned ∧ ¬remitted)) := by
  refine ⟨by decide, ?_⟩
  unfold first lastRule at *
  grind

theorem scopeGap (land : Prop) (assigned : Prop) (remitted : Prop) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-abba» = true) ∧
    (¬land → lastRule rav land assigned True ∧ lastRule rav land assigned False ∧ (first «rabbi-yirmeyah» land remitted ↔ remitted)) := by
  refine ⟨by decide, ?_⟩
  unfold first lastRule at *
  grind

end Talmud.DesignatedLand
