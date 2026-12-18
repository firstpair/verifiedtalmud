import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CongregationDoubt
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 8:2:7.
MODELING: Treat certain membership as implying possibility. Compare the exclusion reported by Jeremiah with the stronger exclusion on possible membership. -/

def bar (p : Person) (certain : Prop) := p=«rabbi-yirmeyah» ∧ certain

def stronger (possible : Prop) := possible

def attribution7 : List String := ["רַב", "יְהוּדָה", "בְשֵׁם", "רַב.", "הֲלָכָה", "כְּרִבִּי", "לִעֶזֶר", "דִּבְרֵי", "חֲכָמִים.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק.", "כְּתִיב", "לֹא", "יָבֹא", "מַמְזֵר", "בִּקְהַל", "יי.", "בְּקָהָל", "בָּרוּר", "אֵינוֹ", "בָא.", "בָּא", "הוּא", "בִקְהַל", "סָפֵק."]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution7.drop 0).take 2 = ["רַב", "יְהוּדָה"]) else
  if p = «rav» then decide ((attribution7.drop 2).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution7.drop 5).take 2 = ["כְּרִבִּי", "לִעֶזֶר"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((attribution7.drop 12).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק."]) else
  false

theorem doubtCase (certain : Prop) (possible : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true) ∧
    ((certain → possible) → (¬(bar «rabbi-yirmeyah» certain ↔ stronger possible) ↔ possible ∧ ¬certain)) := by
  refine ⟨by decide, ?_⟩
  unfold bar stronger at *
  grind

theorem agreementForResolvedCases (certain : Prop) (possible : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true) ∧
    ((possible → certain) → (certain → possible) → (¬bar «rabbi-yirmeyah» certain ↔ ¬stronger possible)) := by
  refine ⟨by decide, ?_⟩
  unfold bar stronger at *
  grind

end Talmud.CongregationDoubt
