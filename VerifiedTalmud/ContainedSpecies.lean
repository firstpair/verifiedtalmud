import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ContainedSpecies
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 8:1:12.
MODELING: For Yohanan’s inference compare location alone with the positive category of an animal within another. Excluded denotes the contrasted creeping creature. -/

def scope (p : Person) (inside : Prop) (animal : Prop) := p=«rabbi-yochanan-b-napacha» ∧ inside ∧ animal

def attribution12 : List String := ["רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "הַשּׁוֹחֵט", "בְּהֵמָה", "וּמָצָא", "בָהּ", "שֶׁקֶץ", "אָסוּר", "בַּאֲכִילָה.", "מַה", "טַעֲמָא", "בְּהֵמָה", "בַּבְּהֵמָה", "תֹאכֵלוּ.", "וְלֹא", "שֶׁקֶץ", "בַּבְּהֵמָה", "תֹאכֵלוּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((attribution12.drop 0).take 2 = ["רִבִּי", "חִיָיה"]) else
  false

theorem excludedCase (inside : Prop) (animal : Prop) (excluded : Prop) : (participant «rabbi-chiyya-b-abba» = true) ∧
    ((excluded → ¬animal) → excluded → ¬scope «rabbi-yochanan-b-napacha» inside animal) := by
  refine ⟨by decide, ?_⟩
  unfold scope at *
  grind

theorem excessScope (inside : Prop) (animal : Prop) (excluded : Prop) : (participant «rabbi-chiyya-b-abba» = true) ∧
    ((excluded ↔ ¬animal) → (inside ∧ ¬scope «rabbi-yochanan-b-napacha» inside animal ↔ inside ∧ excluded)) := by
  refine ⟨by decide, ?_⟩
  unfold scope at *
  grind

end Talmud.ContainedSpecies
