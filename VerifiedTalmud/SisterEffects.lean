import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SisterEffects
open Catalog
set_option autoImplicit false

def effects (p : Person) (m o s : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((m ↔ o) ∧ (o ↔ s))

def attribution8 : List String := ["רִבִּי", "יוֹסֵי", "אוֹמֵר.", "כָּל", "שֶׁהוּא", "פוֹסֵל", "כול׳.", "רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "אֲחוֹת", "אִשְׁתּוֹ", "נְשׂוּאָה", "הוֹאִיל", "וְהוּא", "פוֹסֵל", "עַל", "יְדֵי", "אֲחֵרִים", "פּוֹסֵל", "עַל", "יְדֵי", "עַצְמוֹ.", "וַאֲחוֹת", "אִשְׁתּוֹ", "פְנוּיָה", "הוֹאִיל", "וְאֵינוֹ", "פוֹסֵל", "עַל", "יְדֵי", "אֲחֵרִים", "אֵינוֹ", "פוֹסֵל", "עַל", "יְדֵי", "עַצְמוֹ.", "דָּמַר", "רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "צְרִיכָה", "הִימֶּינּוּ", "גֵט."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((attribution8.drop 0).take 3 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר."]) else
  if p = «rabbi-ila-jerusalem» then decide ((attribution8.drop 6).take 3 = ["כול׳.", "רִבִּי", "הִילָא"]) else
  false

theorem transfer (m o s : Prop) (x : effects «rabbi-shimon-b-lakish» m o s) : (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-ila-jerusalem» = true) ∧
    ((m ↔ s) ∧ ¬ effects «rabbi-shimon-b-lakish» m o (¬s)) := by
  refine ⟨by decide, ?_⟩
  unfold effects at *
  grind

theorem unique (m o s a b : Prop) (x : effects «rabbi-shimon-b-lakish» m o s) (y : effects «rabbi-shimon-b-lakish» m a b) : (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-ila-jerusalem» = true) ∧
    (a=o ∧ b=s) := by
  refine ⟨by decide, ?_⟩
  unfold effects at *
  grind

end Talmud.SisterEffects
