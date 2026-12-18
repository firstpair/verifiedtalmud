import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OuterLimits
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 6:1:5.
MODELING: Compare two reported landmarks on a common depth scale with inclusive endpoints. No ranking of those landmarks assumed. -/

def john (p : Person) (depth : Nat) (visible : Nat) := p=«rabbi-yochanan-b-napacha» ∧ depth≤visible

def lakish (p : Person) (depth : Nat) (teeth : Nat) := p=«rabbi-shimon-b-lakish» ∧ depth≤teeth

def attribution5 : List String := ["תַּמָּן", "תַּנִּינָן.", "כָּל", "הַנָּשִׁים", "מְטַמּוֹת", "בַּבַּיִת", "הַחִיצוֹן.", "אֵי", "זֶה", "בַּיִת", "הַחִיצוֹן.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "עַד", "מָקוֹם", "שֶׁהַתִינּוֹקוֹת", "יוֹשְׁבוֹת", "לַמַּיִם", "וְנִרְאוֹת.", "אָמַר", "לֵיהּ", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "וַהֲלֹא", "כָּל", "הַטֻּמְאוֹת", "שֶׁהִיא", "מְטַמָּא", "אֵינָהּ", "מִטַּמְּאָה", "אֶלָּא", "עַד", "בֵּית", "הַשִּׁינַּיִים.", "תַּנֵּי", "רִבִּי", "זַכַּיי.", "עַד", "בֵּית", "הַשִּׁינַּיִים", "וּמִבֵּין", "הַשִּׁינַּיִים", "וְלִפְנִים.", "רִבִּי", "יוֹסֵי", "בֵּרִבִּי", "בּוּן", "בְּשֵׁם", "שְׁמוּאֵל.", "כָּל", "בֵּית", "הַבּוֹשֶׁת", "קָרוּי", "בַּיִת", "הַחִיצוֹן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-zakkai» then decide ((attribution5.drop 38).take 2 = ["רִבִּי", "זַכַּיי."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution5.drop 46).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּרִבִּי", "בּוּן"]) else
  if p = «shmuel-(amora)» then decide ((attribution5.drop 50).take 2 = ["בְּשֵׁם", "שְׁמוּאֵל."]) else
  false

theorem possibleWitness (visible : Nat) (teeth : Nat) : (participant «rabbi-zakkai» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «shmuel-(amora)» = true) ∧
    ((∃ d : Nat, john «rabbi-yochanan-b-napacha» d visible ∧ ¬lakish «rabbi-shimon-b-lakish» d teeth) ↔ teeth<visible) := by
  refine ⟨by decide, ?_⟩
  unfold john lakish
  constructor
  · rintro ⟨d,⟨_,hd⟩,hh⟩; simp at hh; omega
  · intro h; exact ⟨visible, by simp, by simp; omega⟩

theorem exclusiveRange (depth : Nat) (visible : Nat) (teeth : Nat) : (participant «rabbi-zakkai» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (¬(john «rabbi-yochanan-b-napacha» depth visible ↔ lakish «rabbi-shimon-b-lakish» depth teeth) ↔ (teeth<depth ∧ depth≤visible) ∨ (visible<depth ∧ depth≤teeth)) := by
  refine ⟨by decide, ?_⟩
  unfold john lakish at *
  grind

end Talmud.OuterLimits
