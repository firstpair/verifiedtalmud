import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BeforeFair
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 1:4:3.
MODELING: Distinguish Johanan’s initial report from its confirmed restriction to merchandise assembled beforehand. No converse permission implied. -/

def broad (p : Person) (exchange : Prop) (prohibited : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (exchange → prohibited)

def restricted (p : Person) (exchange : Prop) (early : Prop) (prohibited : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (exchange ∧ early → prohibited)

def attribution3 : List String := ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "הֶחֱלִיף", "בְּהֵמָה", "בָעֲבוֹדְה", "זָרָה", "אֲסוּרָה.", "רַב", "חִסְדָּא", "בָעֵי.", "אִילּוּ", "הִשְׁתַּחֲוָה", "לָהּ", "לֹא", "אָסְרָהּ.", "מִפְּנֵי", "שֶׁהֶחֱלִיף", "בְּהֵמָה", "בָעֲבוֹדְה", "זָרָה", "אָסְרָהּ.", "דִּילְמָא", "בִפְרַגְמַטְיָא", "שֶׁנִּכְנְסָה", "קוֹדֶם", "לִירִיד", "אִיתְאֲמָרַת.", "אֲתַא", "רִבִּי", "זְעִירָא", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "הֶחֱלִיף", "בְּהֵמָה", "בָעֲבוֹדְה", "זָרָה", "אָסְרָהּ.", "בִפְרַגְמַטְיָא", "שֶׁנִּכְנְסָה", "קוֹדֶם", "לִירִיד", "אִיתְאֲמָרַת.", "אָמַר", "רִבִּי", "אַבָּהוּ.", "אָסוּר", "לַעֲשׂוֹת", "חֲבִילָה", "בִירִיד.", "וְתַנֵּי", "כֵן.", "לֹא", "יִשְׁאַל", "בִּשְׁלוֹמוֹ", "בְמָקוֹם", "שֶׁהוּא", "מִתְחַשֵּׁב.", "מְצָאוֹ", "לְפִי", "דַרְכּוֹ", "שׁוֹאֵל", "בִּשְׁלוֹמוֹ", "בְּכוֹבֶד", "רֹאשׁ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution3.drop 0).take 10 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "הֶחֱלִיף", "בְּהֵמָה", "בָעֲבוֹדְה", "זָרָה", "אֲסוּרָה."]) else
  if p = «rav-chisda» then decide ((attribution3.drop 10).take 2 = ["רַב", "חִסְדָּא"]) else
  if p = «rav-zera» then decide ((attribution3.drop 31).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem narrowAnswer (exchange : Prop) (early : Prop) (prohibited : Prop) : (participant «rabbi-abahu» = true ∧
     participant «rav-chisda» = true ∧
     participant «rav-zera» = true) ∧
    (restricted «rabbi-yochanan-b-napacha» exchange early prohibited ∧ ¬broad «rabbi-yochanan-b-napacha» exchange prohibited ↔ exchange ∧ ¬early ∧ ¬prohibited) := by
  refine ⟨by decide, ?_⟩
  unfold broad restricted at *
  grind

theorem undecidedBranch (early : Prop) : (participant «rabbi-abahu» = true ∧
     participant «rav-chisda» = true ∧
     participant «rav-zera» = true) ∧
    (¬early → restricted «rabbi-yochanan-b-napacha» True early True ∧ restricted «rabbi-yochanan-b-napacha» True early False) := by
  refine ⟨by decide, ?_⟩
  unfold restricted at *
  grind

end Talmud.BeforeFair
