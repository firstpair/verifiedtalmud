import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SafekeepingWrit
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 14:1:5.
MODELING: Zeira and Ila identify inability to preserve the document as the obstacle. Model the family-assistance and lucid-interval answers under that account. Neither is a general finding of capacity. -/

def route (p : Person) (family : Prop) (lucid : Prop) :=
 (p=«rav-zera» ∧ (family ∨ lucid)) ∨ (p=«rabbi-ila-jerusalem» ∧ (family ∨ lucid))

def attribution5 : List String := ["נִשְׁתַּטָּה", "לֹא", "יוֹצִיא.", "דְּבֵית", "רִבִּי", "יִנַּאי", "אָמְרֵי.", "מִפְּנֵי", "גְדֵירָה.", "רִבִּי", "זְעִירָה", "וְרִבִּי", "אִילָא", "תְּרֵיהוֹן", "אָמְרִין.", "שֶׁאֵינָהּ", "יְכוֹלָה", "לְשַׁמֵּר", "אֶת", "גִּיטָּהּ.", "רִבִּי", "נְחֶמְיָה", "בַּר", "מַר", "עוּקְבָּן", "בְּרֵיהּ", "דְּרִבִּי", "יוֹסֵי", "אָמַר", "תְּלָתָא.", "עָבַר", "וְגֵירַשׁ.", "מָאן", "דְּאָמַר.", "מִפְּנֵי", "גְדֵירָה.", "גֵּירַשׁ.", "מָאן", "דְּאָמַר.", "שֶׁאֵינָהּ", "יְכוֹלָה", "לְשַׁמֵּר", "אֶת", "גִּיטָּהּ.", "אָסוּר.", "יֵשׁ", "לָהּ", "בֵּן", "וְאָב", "וְאָח.", "מָאן", "דְּאָמַר.", "מִפְּנֵי", "גְדֵירָה.", "אָסוּר.", "מָאן", "דְּאָמַר.", "שֶׁאֵינָהּ", "יְכוֹלָה", "לְשַׁמֵּר", "אֶת", "גִּיטָּהּ.", "יֵשׁ", "לָהּ", "אָב", "וִיכוֹלָה", "הִיא", "לִשְׁמוֹר", "אֶת", "גִּיטָּהּ.", "פְּעָמִים", "שׁוֹטָה", "פְעָמִים", "חֲלוּמָה.", "מָאן", "דְּאָמַר.", "מִפְּנֵי", "גְדֵירָה.", "אָסוּר.", "מָאן", "דְּאָמַר.", "שֶׁאֵינָהּ", "יְכוֹלָה", "לְשַׁמֵּר", "אֶת", "גִּיטָּהּ.", "יֵשׁ", "לָהּ", "עִיתִּים", "וִיכוֹלָה", "הִיא", "לְשַׁמֵּר", "אֶת", "גִּיטָּהּ."]

def participant (p : Person) : Bool :=
  if p = «the-house-of-rebbi-yanna» then decide ((attribution5.drop 3).take 3 = ["דְּבֵית", "רִבִּי", "יִנַּאי"]) else
  if p = «rebbi-nehemiah-b-uqban» then decide ((attribution5.drop 20).take 5 = ["רִבִּי", "נְחֶמְיָה", "בַּר", "מַר", "עוּקְבָּן"]) else
  false

theorem contrast (family : Prop) (lucid : Prop) : (participant «the-house-of-rebbi-yanna» = true ∧
     participant «rebbi-nehemiah-b-uqban» = true) ∧
    (¬route «rav-zera» family lucid ∧ ¬route «rabbi-ila-jerusalem» family lucid ↔ ¬family ∧ ¬lucid) := by
  refine ⟨by decide, ?_⟩
  have ne : «rav-zera» ≠ «rabbi-ila-jerusalem» := by decide
  unfold route; grind

theorem intersection (family : Prop) (lucid : Prop) : (participant «the-house-of-rebbi-yanna» = true ∧
     participant «rebbi-nehemiah-b-uqban» = true) ∧
    (route «rav-zera» family lucid ∧ ¬route «rabbi-ila-jerusalem» False lucid ↔ family ∧ ¬lucid) := by
  refine ⟨by decide, ?_⟩
  have ne : «rav-zera» ≠ «rabbi-ila-jerusalem» := by decide
  unfold route; grind

end Talmud.SafekeepingWrit
