import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TitheBenefitChoice
open Catalog

/- SOURCE: Jerusalem Talmud Demai 6:2:5.
MODELING: Model the last exchange as two readings of the recipient choice provision. Take compensated designation as the disputed additional case, leaving ordinary distribution free of compensation available. -/

def broad (p : Person) (freeChoice : Prop) := p=«rabbi-yose-b-chanina» ∧ freeChoice

def limited (p : Person) (freeChoice : Prop) (consideration : Prop) := p=«rabbi-yochanan-b-napacha» ∧ freeChoice ∧ ¬consideration

def attribution5 : List String := ["יִשְׂרָאֵל", "שֶׁקִּיבֵּל", "שָׂדֶה", "מִיִּשְׂרָאֵל", "עַל", "מְנָת", "שֶׁיְּהוּ", "הַמַּעְשְׂרוֹת", "שֶׁל", "זֶה", "אָסוּר.", "שֶׁאֶטְּלֵם", "אֲנִי", "וְאֶתְּנֵם", "לְזֶה", "מוּתָּר.", "וְלֹא", "דָא", "הִיא", "קַדְמִיָיתָא.", "אָמַר", "רִבִּי", "אָחָא", "אִם", "תִּירְצֶה", "בֵּינֵיהֶן.", "אָמַר", "רִבִּי", "יוֹסֵי", "הָא", "דְתֵימַר", "מוּתָּר", "בְּשֶׁקִּיבְּלָהּ", "כְּדֶרֶךְ", "הַמְקַבְּלִין.", "וְהֵן", "דְּאַתְּ", "אָמַר", "אָסוּר", "בְּשֶׁלֹּא", "קִיבְּלָהּ", "מִמֶּנּוּ", "כְּדֶרֶךְ", "הַמְקַבְּלִין.", "אֲתְיָא", "דְּרִבִּי", "יוֹסֵי", "כְּרִבִּי", "יוֹחָנָן.", "וּדְרִבִּי", "אָחָא", "כְּרִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "חֲנִינָה.", "דְּרִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "חֲנִינָא", "אָמַר", "אָדָם", "נוֹתֵן", "מַעְשְׂרוֹתָיו", "בְּטוֹבַת", "הֲנָיָיה.", "רִבִּי", "יוֹחָנָן", "אָמַר", "אֵין", "אָדָם", "מֵבִיא", "מַעְשְׂרוֹתָיו", "בְּטוֹבַת", "הֲנָאָה.", "מַאי", "טַעְמָא", "דְּרִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָא", "וְאִישׁ", "אֶת", "קֳדָשָׁיו", "לוֹ", "יִהְיוּ.", "מַה", "עֲבַד", "לֵיהּ", "רִבִּי", "יוֹחָנָן", "יִתְּנֵם", "לְכָל", "מִי", "שֶׁיִּרְצֶה."]

def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((attribution5.drop 20).take 3 = ["אָמַר", "רִבִּי", "אָחָא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution5.drop 26).take 4 = ["אָמַר", "רִבִּי", "יוֹסֵי", "הָא"]) else
  false

theorem scopeDifference (freeChoice : Prop) (consideration : Prop) : (participant «rav-aha» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (broad «rabbi-yose-b-chanina» freeChoice ∧ ¬limited «rabbi-yochanan-b-napacha» freeChoice consideration ↔ freeChoice ∧ consideration) := by
  refine ⟨by decide, ?_⟩
  unfold broad limited at *
  grind

theorem noConverse (freeChoice : Prop) (consideration : Prop) : (participant «rav-aha» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (¬limited «rabbi-yochanan-b-napacha» freeChoice consideration → (broad «rabbi-yose-b-chanina» freeChoice → consideration) ∧ ¬limited «rabbi-yochanan-b-napacha» False False ∧ ¬limited «rabbi-yochanan-b-napacha» True True) := by
  refine ⟨by decide, ?_⟩
  unfold broad limited at *
  grind

end Talmud.TitheBenefitChoice
