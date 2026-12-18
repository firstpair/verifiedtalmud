import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AftergrowthConditions
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 5:1:2.
MODELING: Hiyya’s two materials can lift but leave different duties. Track completion of the residual requirements alone, without reading the ambiguous numerical quotation as a threshold. -/

def complete (p : Person) (untithed : Prop) (aftergrowth : Prop) (allocated : Prop) (eligible : Prop) := p=«rabbi-chiyya» ∧ (untithed → allocated) ∧ (aftergrowth → eligible)

def attribution2 : List String := ["הלכה:", "סְאָה", "תְרוּמָה", "טְמֵאָה", "כו׳.", "תַּנֵּי", "רִבִּי", "חִיָיה", "טֵבֵל", "מַעֲלֶה", "וּסְפִיחֵי", "שְׁבִיעִית", "מַעֲלִין.", "טֵבֵל", "מַעֲלֶה", "שֵׁם", "לְמַעְשְׂרוֹתָיו.", "סְפִיחֵי", "שְׁבִיעִית", "מַעֲלִין", "וְיִנָּתְנוּ", "לְאוֹכְלֵיהֶן.", "אָמַר", "רִבִּי", "יוֹסֵי", "מַתְנִיתָא", "אָמְרָה", "כֵן", "סְאָה", "תְרוּמָה", "שֶׁנָּפְלָה", "לְפָחוֹת", "מִמֵּאָה", "תֵעָלֶה", "מִפְּנֵי", "שֶׁהוּא", "פָּחוֹת", "מִמֵּאָה", "הָא", "מֵאָה", "מַעֲלֶה.", "לֹא", "טֵבֵל", "הוּא."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution2.drop 23).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem differentObligations (untithed : Prop) (aftergrowth : Prop) (allocated : Prop) (eligible : Prop) : (participant «rabbi-yose-b-zevida» = true) ∧
    (¬allocated → eligible → (complete «rabbi-chiyya» untithed aftergrowth allocated eligible ↔ ¬untithed)) := by
  refine ⟨by decide, ?_⟩
  unfold complete at *
  grind

theorem neitherSubstitutes (untithed : Prop) (aftergrowth : Prop) (allocated : Prop) (eligible : Prop) : (participant «rabbi-yose-b-zevida» = true) ∧
    (untithed → aftergrowth → (complete «rabbi-chiyya» untithed aftergrowth allocated eligible ↔ allocated ∧ eligible)) := by
  refine ⟨by decide, ?_⟩
  unfold complete at *
  grind

end Talmud.AftergrowthConditions
