import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 1:3:5. Jeremiah and Zeira each rely on the other. The figs are consumed without tithing.
MODEL: Conditional on consumption. Either person putting the figs in order suffices. In the illustrative decision model each acts exactly when not relying on the other.
-/
namespace Talmud.FigAssumptions
open Catalog

def acts (p : Person) (trustReceiver trustSender : Prop) :=
  if p = «rabbi-yirmeyah» then ¬ trustReceiver else ¬ trustSender

def prepared (a b : Person) (x y : Prop) := acts a x y ∨ acts b x y

def attribution5 : List String := ["רִבִּי", "יִרְמְיָה", "שְׁלַח", "לְרִבִּי", "זְעִירָא", "חָדָא", "מְסָאנָא", "דִתְאֵנִים", "דְּלָא", "מְתַקְּנָא.", "וַהֲוָה", "רִבִּי", "יִרְמְיָה", "סְבַר", "מֵימָר", "מַה", "רִבִּי", "זְעִירָא", "מֵיכוּל", "דְּלָא", "מְתַקְּנָא.", "וַהֲוָה", "רִבִּי", "זְעִירָא", "סְבַר", "מֵימָר", "מַה", "אֵיפְשַׁר", "דְּרִבִּי", "יִרְמְיָה", "מְשַׁלְּחָה", "לִי", "מִילָּא", "דְּלָא", "מְתַקְּנָא.", "מַה", "בֵּין", "דֵּין", "לְדֵין", "אִיתַכְלָת", "טֵבֵל.", "לְמָחָר", "קָם", "עִימֵּיהּ", "אֲמַר", "לֵיהּ", "הַהִיא", "מְסָנָתָא", "דִּשְׁלַחְתְּ", "לִי", "אֶתְמֹל", "מְתַקְּנָא", "הֲוָת.", "אֲמַר", "לֵיהּ", "אָמְרִית", "מַה", "רִבִּי", "זְעִירָא", "מֵיכוּל", "מִילָּה", "דְּלָא", "מְיתַקְּנָה.", "אֲמַר", "לֵיהּ", "אוּף", "אֲנָא", "אָמְרִית", "כֵּן", "הֲוָה", "רִבִּי", "יִרְמְיָה", "מְשַׁלְּחָה", "לִי", "מִילָּה", "דְּלָא", "מְתַקְּנֵיהּ.", "רִבִּי", "אַבַּא", "בַּר", "זְמִינָא", "בְּשֵׁם", "רִבִּי", "זְעִירָא", "אָמַר", "אִין", "הֲווֹן", "קַדְמָּאֵי", "בְּנֵי", "מַלְאָכִים", "אֲנָן", "בְּנֵי", "נַשׁ.", "וְאִין", "הֲווֹן", "בְּנֵי", "נַשׁ", "אֲנָן", "חֲמֹרִין.", "אָמַר", "רִבִּי", "מָנָא", "בְּהַהִיא", "שַׁעֲתָא", "אָמְרִין", "אֲפִילוּ", "לַחֲמָרָתֵיהּ", "דְּרִבִּי", "פִינְחָס", "בֶּן", "יָאִיר", "לָא", "אִידְמִינָן."]

def participant (p : Person) : Bool :=
  if p = «rebbi-abba-b-zamina» then decide ((attribution5.drop 77).take 4 = ["רִבִּי", "אַבַּא", "בַּר", "זְמִינָא"]) else
  if p = «mana-demai-first-chapter» then decide ((attribution5.drop 100).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rabbi-pinchas-b-yair» then decide ((attribution5.drop 107).take 4 = ["דְּרִבִּי", "פִינְחָס", "בֶּן", "יָאִיר"]) else
  false

theorem failure (x y : Prop) :
    (participant «rebbi-abba-b-zamina» = true ∧
     participant «mana-demai-first-chapter» = true ∧
     participant «rabbi-pinchas-b-yair» = true) ∧
    (¬ prepared «rabbi-yirmeyah» «rav-zera» x y ↔ x ∧ y) := by
  refine ⟨by decide, ?_⟩
  simp [prepared,acts, «rabbi-yirmeyah», «rav-zera»,not_or]

theorem sharedPolicy (t : Prop) :
    (participant «rebbi-abba-b-zamina» = true ∧
     participant «mana-demai-first-chapter» = true ∧
     participant «rabbi-pinchas-b-yair» = true) ∧
    (acts «rabbi-yirmeyah» t t ↔ acts «rav-zera» t t) := by
  refine ⟨by decide, ?_⟩
  simp [acts]

theorem reliableExpectations (x y : Prop)
    (sender : x → acts «rav-zera» x y) :
    (participant «rebbi-abba-b-zamina» = true ∧
     participant «mana-demai-first-chapter» = true ∧
     participant «rabbi-pinchas-b-yair» = true) ∧
    (prepared «rabbi-yirmeyah» «rav-zera» x y) := by
  refine ⟨by decide, ?_⟩
  simp [acts,prepared, «rabbi-yirmeyah», «rav-zera»] at *
  grind

end Talmud.FigAssumptions
