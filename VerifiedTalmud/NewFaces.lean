import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NewFaces
open Catalog
set_option autoImplicit false

def retained (p : Person) (d : Nat) (newFaces : Bool) :=
  if p = «rabbi-eliezer-b-hyrcanus» then 2 ≤ d ∧ newFaces = false
  else 3 ≤ d

def attribution3 : List String := ["רִבִּי", "זְעִירָה", "רַב", "יִרְמְיָה", "בְשֵׁם", "רַב", "הֲלָכָה", "כְרִבִּי", "אֱלִיעֶזֶר", "בִּנְתִינָה", "וּכְרִבִּי", "יְהוֹשֻׁעַ", "בַּחֲלִיצָה.", "רִבִּי", "זְעִירָא", "בָּעֵי", "נָתַן", "בְּיוֹם", "הַשֵּׁנִי", "כְּרִבִּי", "אֱלִיעֶזֶר", "מַהוּ", "שֶׁיַּעֲשֶׂה", "רִבִּי", "אֱלִיעֶזֶר", "כְּרִבִּי", "יְהוֹשֻׁעַ", "שֶׁלֹּא", "לַחְלוֹץ.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "וְכֵינִי", "נָתָן", "בַּיּוֹם", "הַשֵּׁנִי", "כְּרִבִּי", "אֱלִיעֶזֶר", "נַעֲשֶׂה", "רִבִּי", "אֱלִיעֶזֶר", "כְּרִבִּי", "יְהוֹשֻׁעַ", "שֶׁלֹּא", "לַחְלוֹץ", "וְאִין", "כֵינִי", "נֵימָא", "הֲלָכָה", "כְרִבִּי", "אֱלִיעֶזֶר."]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution3.drop 0).take 2 = ["רִבִּי", "זְעִירָה"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution3.drop 2).take 2 = ["רַב", "יִרְמְיָה"]) else
  if p = «rav» then decide ((attribution3.drop 4).take 2 = ["בְשֵׁם", "רַב"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution3.drop 30).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  false

theorem exactly (d : Nat) (h : d ≤ 7) (f : Bool) :
    (participant «rav-zera» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rav» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (¬(retained «rabbi-eliezer-b-hyrcanus» d f ↔ retained «rabbi-yehoshua-b-hananyah» d f) ↔
      (d = 2 ∧ f = false) ∨ (3 ≤ d ∧ d ≤ 7 ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> simp [retained,show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» by decide] <;> omega

theorem combined (d : Nat) (h : 3 ≤ d ∧ d ≤ 7) (f : Bool) :
    (participant «rav-zera» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rav» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (retained «rabbi-yehoshua-b-hananyah» d f ∧
    (retained «rabbi-eliezer-b-hyrcanus» d f ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  simp [retained,show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» by decide]
  omega

end Talmud.NewFaces
