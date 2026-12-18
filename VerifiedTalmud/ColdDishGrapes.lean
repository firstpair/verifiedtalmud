import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ColdDishGrapes
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 4:1:9–10.
MODELING: Model Rav's cup and serving-dish distinction with an independent trigger for heat. Restrict to one of the two destinations. Exclude the later empty-pot dispute. -/

def rule (p : Person) (cup : Prop) (heat : Prop) (liable : Prop) := p=rav ∧ (liable ↔ cup ∨ heat)

def choice (cup : Prop) (dish : Prop) := ¬(cup ↔ dish)

def attribution9 : List String := ["רִבִּי", "זְעִירָא", "רִבִּי", "חִיָיא", "בַּר", "אַשִּׁי", "בְּשֵׁם", "רַב", "אֶשְׁכּוֹל", "שֶׁסְּחָטוֹ", "לַכּוֹס", "נִטְבָּל.", "לְתַמְחוּי", "לֹא", "נִטְבָּל."]
def attribution10 : List String := ["בְּלֹא", "כָךְ", "אֵין", "הָאוֹר", "טוֹבֵל.", "תִּיפְתָּר", "בְּתַבְשִׁיל", "צוֹנִין.", "לִקְדֵירָה", "חַיָיב.", "אָמַר", "רִבִּי", "לָ‍עְזָר", "לִקְדֵירָה", "רֵיקָנִית", "הִיא.", "מַתְנִיתִין", "לֹא", "אָמְרָה", "כֵּן", "אֶלָּא", "הַמְקַפֶּה", "לְתַבְשִׁיל", "פָּטוּר.", "לִקְדֵירָה", "חַיָיב.", "מִפְּנֵי", "שֶׁהוּא", "כְבוֹר", "קָטָן."]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution9.drop 0).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rav-chiya-b-ashi» then decide ((attribution9.drop 2).take 4 = ["רִבִּי", "חִיָיא", "בַּר", "אַשִּׁי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution10.drop 11).take 2 = ["רִבִּי", "לָ‍עְזָר"]) else
  false

theorem whyAColdDish (cup : Prop) (dish : Prop) (heat : Prop) (liable : Prop) : (participant «rav-zera» = true ∧
     participant «rav-chiya-b-ashi» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    (choice cup dish → rule rav cup heat liable → dish → (¬liable ↔ ¬heat)) := by
  refine ⟨by decide, ?_⟩
  unfold rule choice at *
  grind

theorem heatMasksDestination (cup : Prop) (dish : Prop) (heat : Prop) (liable : Prop) : (participant «rav-zera» = true ∧
     participant «rav-chiya-b-ashi» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    (rule rav cup heat liable → choice cup dish → (rule rav dish heat liable ↔ heat)) := by
  refine ⟨by decide, ?_⟩
  unfold rule choice at *
  grind

end Talmud.ColdDishGrapes
