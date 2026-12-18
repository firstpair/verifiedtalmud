import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LivingAndDeadUses
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 8:3:9.
MODELING: Model the selection test reported in Rabbi Simai's name. Within the two proposed uses, burial goods fail the living-use premise and anointing satisfies the asymmetry. -/

def test (p : Person) (living : Prop) (dead : Prop) := p=«rebbi-simai» ∧ living ∧ ¬dead

def cases (living : Prop) (dead : Prop) (burial : Prop) (anoint : Prop) := (burial ∨ anoint) ∧ (burial → ¬living) ∧ (anoint → living ∧ ¬dead)

def attribution9 : List String := ["מִנַּיִין", "שֶׁהִיא", "מְחוּוָר", "בַּעֲשֵׂה.", "רִבִּי", "לָעְזָר", "בְשֵׁם", "רִבִּי", "סִימַיי.", "לֹא", "נָתַתִּי", "מִמֶּנּוּ", "לְמֵת.", "מָה", "נָן", "קַיָימִין.", "אִם", "לְהָבִיא", "לוֹ", "אָרוֹן", "וְתָכְרִיכִין", "דָּבָר", "שֶׁהוּא", "אָסוּר", "לַחַי.", "לַחַי", "הוּא", "אָסוּר.", "לֹא", "כָּל", "שֶׁכֵּן", "לַמֵּת.", "אֵי", "זֶהוּ", "דָבָר", "שֶׁהוּא", "מוּתָּר", "לַחַי", "וְאָסוּר", "לַמֵּת.", "הֲוֵי", "אוֹמֵר.", "זֹה", "סִיכָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution9.drop 4).take 2 = ["רִבִּי", "לָעְזָר"]) else
  false

theorem eliminatingShrouds (living : Prop) (dead : Prop) (burial : Prop) (anoint : Prop) : (participant «rabbi-elazar-b-pedat» = true) ∧
    (cases living dead burial anoint → test «rebbi-simai» living dead → anoint ∧ ¬burial) := by
  refine ⟨by decide, ?_⟩
  unfold test cases at *
  grind

theorem needForTheLivingCriterion (living : Prop) (dead : Prop) (burial : Prop) (anoint : Prop) : (participant «rabbi-elazar-b-pedat» = true) ∧
    (cases living dead burial anoint → ¬dead → (¬test «rebbi-simai» living dead ↔ burial)) := by
  refine ⟨by decide, ?_⟩
  unfold test cases at *
  grind

end Talmud.LivingAndDeadUses
