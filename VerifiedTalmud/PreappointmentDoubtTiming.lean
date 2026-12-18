import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 3:2:10. The corrected chronology makes awareness of doubt precede appointment and certainty follow it.
MODEL: Compare when the case is fixed on each reading. Assume one appointment, doubt no later than certainty and no subsequent removal. Only the strictly straddling example yields the stated opposed verdicts.
-/
namespace Talmud.PreappointmentDoubtTiming
open Catalog

def test (v : Person) (d a c : Nat) := d≤c ∧ (v=«rabbi-shimon-b-lakish» ∧ d<a ∨ v=«rabbi-yochanan-b-napacha» ∧ c<a)

def attribution10 : List String := ["אָכַל", "חֲמִשָּׁה", "זֵיתִים", "וְנוֹדַע", "לוֹ", "בִסְפֵיקוֹ", "מִשֶּׁנִּתְמַנֶּה", "וּבְבֵית", "דִּין", "מֵעָבַר.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "פָּטוּר.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "חַיָיב.", "כֵּן", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "לִפְטוֹר", "וְלֹא", "לְחִיּוּב.", "אֶלָּא", "כֵינִי.", "אָכַל", "חֲמִשָּׁה", "זֵיתִים", "וְנִתְוַודַּע", "לוֹ", "בִסְפֵיקוֹ", "עַד", "שֶׁלֹּא", "נִתְמַנֶּה", "וְוַדָּייוֹ", "מִשֶּׁנִּתְמַנֶּה.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "דּו", "אָמַר.", "יְדִיעַת", "סְפֵיקוֹ", "קוֹבְעָתוֹ", "לְחַטָּאוֹ.", "דּוּ", "אָמַר.", "חַיָיב.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "דּו", "אָמַר.", "אֵין", "יְדִיעַת", "סְפֵיקוֹ", "קוֹבְעָתוֹ", "לְחַטָּאוֹ.", "דּוּ", "אָמַר.", "פָּטוּר.", "הַכֹּל", "מוֹדִין", "שֶׁאִם", "הָיְתָה", "רִאשׁוֹנָה", "קַיֶימֶת", "שֶׁהִיא", "נִדְחֵית.", "מַה", "יֵעָשֶׂה", "בָהּ.", "רִבִּי", "יָסָא", "אָמַר.", "תְּלוּיָה", "בְכַפָּרָה.", "אָמַר", "רִבִּי", "זְעִירָא.", "כָּל", "שֶׁלֹּא", "נִרְאִית", "לֹא", "הִיא", "וְלֹא", "דָמֶיהָ", "מֵתָה", "מִיָּד."]

def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((attribution10.drop 84).take 2 = ["רִבִּי", "יָסָא"]) else
  if p = «rav-zera» then decide ((attribution10.drop 90).take 2 = ["רִבִּי", "זְעִירָא."]) else
  false

theorem criterion (d a c : Nat) :
    (participant «rabbi-assi» = true ∧
     participant «rav-zera» = true) ∧
    (test «rabbi-shimon-b-lakish» d a c ∧ ¬test «rabbi-yochanan-b-napacha» d a c ↔ d<a ∧ a≤c) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (d a c : Nat) (h : test «rabbi-shimon-b-lakish» d a c) (q : ¬test «rabbi-yochanan-b-napacha» d a c) :
    (participant «rabbi-assi» = true ∧
     participant «rav-zera» = true) ∧
    (test «rabbi-yochanan-b-napacha» d (c+1) c ∧ ¬test «rabbi-shimon-b-lakish» d d c ∧ c-d=(a-d)+(c-a)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.PreappointmentDoubtTiming
