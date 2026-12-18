import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GrainExperiment
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 2:4:3–4.
MODELING: Yohanan ben Nuri and the Rabbis dispute the result rather than whether checking took place. Use the capacity standard as the shared bridge. -/

def positive (p : Person) (tested : Prop) (capable : Prop) := p=«rabbi-yohanan-b-nuri» ∧ tested ∧ capable

def negative (tested : Prop) (capable : Prop) := tested ∧ ¬capable

def testRule (capable : Prop) (liable : Prop) := liable ↔ capable

def attribution3 : List String := ["אָמַר", "רִבִּי", "מָנָא.", "אָזְלִית", "לְקַיְסָרִין", "וּשְׁמָעִית", "רִבִּי", "אַחֲוָוא", "בַּר", "זְעוֹרָא", "(אֲמַר", "וַאֲנָא)", "[אַבָּא]", "הֲוָה", "אֲמַר", "לָהּ", "בְּשֵׁם", "רִבִּי", "יִשְׁמָעֵאל.", "נֶאֱמַר", "לֶחֶם", "בַּפֶּסַח", "וְנֶאֱמַר", "לֶחֶם", "בַּחַלָּה.", "מַה", "לֶחֶם", "שֶׁנֶּאֱמַר", "בַּפֶּסַח", "דָּבָר", "שֶׁהוּא", "בָא", "לִידֵי", "מַצָּה", "וְחָמֵץ.", "אַף", "לֶחֶם", "שֶׁנֶּאֱמַר", "בַּחַלָּה", "דָּבָר", "שֶׁהוּא", "בָא", "לִידֵי", "מַצָּה", "וְחָמֵץ.", "וּבָדְקוּ", "וּמָצְאוּ", "שֶׁאֵין", "לָךְ", "בָּא", "לִידֵי", "מַצָּה", "וְחָמֵץ", "אֶלָּא", "חֲמֶשֶׁת", "הַמִּינִין", "בִּלְבַד.", "ושְׁאָר", "כָּל", "הַמִּינִין", "אֵינָן", "בָּאִין", "לִידֵי", "מַצָּה", "וְחָמֵץ", "אֶלָּא", "לִידֵי", "סִירְחוֹן."]

def participant (p : Person) : Bool :=
  if p = «mana-five-grains» then decide ((attribution3.drop 1).take 2 = ["רִבִּי", "מָנָא."]) else
  if p = «ahava-b-rabbi-zeira» then decide ((attribution3.drop 6).take 4 = ["רִבִּי", "אַחֲוָוא", "בַּר", "זְעוֹרָא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution3.drop 17).take 2 = ["רִבִּי", "יִשְׁמָעֵאל."]) else
  false

theorem sharedProcedure (tested : Prop) (capable : Prop) : (participant «mana-five-grains» = true ∧
     participant «ahava-b-rabbi-zeira» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    (positive «rabbi-yohanan-b-nuri» tested capable ∨ negative tested capable ↔ tested) := by
  refine ⟨by decide, ?_⟩
  unfold positive negative at *
  grind

theorem liabilityIdentifiesReading (tested : Prop) (capable : Prop) (liable : Prop) : (participant «mana-five-grains» = true ∧
     participant «ahava-b-rabbi-zeira» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    (testRule capable liable → tested → (positive «rabbi-yohanan-b-nuri» tested capable ↔ liable) ∧ (negative tested capable ↔ ¬liable)) := by
  refine ⟨by decide, ?_⟩
  unfold positive negative testRule at *
  grind

end Talmud.GrainExperiment
