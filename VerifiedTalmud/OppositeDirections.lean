import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OppositeDirections
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 4:5:4–5.
MODELING: Project two opposite locations and their shared prayer target to one axis. Facing denotes a point ahead of the worshipper. Apply the same orientation in standing and ruined states under the respective expositions. Exclude inability to orient. -/

def direction (place : Nat) (target : Nat) (facing : Nat) := (place<target → place<facing) ∧ (target<place → facing<place)

def standing (p : Person) (place : Nat) (target : Nat) (facing : Nat) (built : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (built → ((place<target → place<facing) ∧ (target<place → facing<place)))

def ruin (p : Person) (place : Nat) (target : Nat) (facing : Nat) (built : Prop) := p=«rabbi-abun-jerusalem» ∧ (¬built → ((place<target → place<facing) ∧ (target<place → facing<place)))

def attribution5 : List String := ["אָמַר", "רִבִּי", "יְהוֹשֻׁע", "בֶּן", "לֵוִי", "הוּא", "הַהֵיכָל", "לִפְנָי", "לִפְנִים.", "הֵיכָל", "שֶׁכָּל", "הַפָּנִים", "פּוֹנִין", "לוֹ.", "עַד", "כְּדוֹן", "בְּבִינְיָינוֹ.", "בְּחוּרְבָּנוֹ", "מְנַיִּין.", "אָמַר", "רִבִּי", "אָבוּן", "בָּנוּי", "לְתַלְפִּיּוֹת.", "תֵּל", "שֶׁכָּל", "הַפִּיּוֹת", "מִתְפַּלְלִין", "עָלָיו.", "בִּבְרָכָה", "בְּקִרְיַת", "שְׁמַע", "וּבִתְפִילָּה.", "בִּבְרָכָה", "בּוֹנֵה", "יְרוּשָׁלַיִם.", "בִּתְפִילָּה", "אֱלֹהֵי", "דָוִד", "וּבוֹנֶה", "יְרוּשָׁלַיִם.", "בְּקִרְיַת", "שְׁמַע", "פּוֹרֵשׂ", "סוּכַּת", "שָׁלוֹם", "עָלֵינוּ", "וְעַל", "עַמּוֹ", "יִשְׂרָאֵל", "[מְנַחֵם", "צִיּוֹן", "וּבוֹנֵה]", "יְרוּשָׁלַיִם."]

def participant (p : Person) : Bool :=
  if p = «king-david» then decide ((attribution5.drop 37).take 2 = ["אֱלֹהֵי", "דָוִד"]) else
  false

theorem commonRequirement (place : Nat) (target : Nat) (facing : Nat) (built : Prop) : (participant «king-david» = true) ∧
    (standing «rabbi-yehoshua-b-levi» place target facing built ∧ ruin «rabbi-abun-jerusalem» place target facing built ↔ direction place target facing) := by
  refine ⟨by decide, ?_⟩
  unfold direction standing ruin at *
  grind

theorem convergence (a : Nat) (b t x y : Nat) : (participant «king-david» = true) ∧
    (a<t → t<b → direction a t x → direction b t y → a<x ∧ y<b) := by
  refine ⟨by decide, ?_⟩
  unfold direction at *
  grind

end Talmud.OppositeDirections
