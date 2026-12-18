import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ValuationPanel
open Catalog
set_option autoImplicit false

def appraise (p : Person) (l m t : Nat) := p=«rabbi-yaakov-b-acha» ∧ (t=10*l+3*m)

def attribution7 : List String := ["וּבַקַּרְקָעוֹת", "תִּשְׁעָה", "וְכֹהֵן.", "כְּנֶגֶד", "עֲשָׂרָה", "כֹהֲנִים", "הָאָמוּרִין", "בַּפָּרָשָׁה.", "וְיִהְיוּ", "כוּלָּם", "כֹּהֲנִים.", "רִיבּוּי", "אַחַר", "רִיבּוּי", "לְמָעֵט.", "וְיִהְיוּ", "כוּלָּן", "יִשְׂרָאֵל.", "אֵין", "הַפָּרָשָׁה", "יוֹצְאָה", "בְלֹא", "כֹהֵן.", "עַד", "כְּדוֹן.", "בַּמַּקְדִּישׁ", "גּוּפָהּ", "שֶׁלְשָׂדֶה.", "אָמַר.", "דְּמֵי", "שָׂדִי", "עָלַי.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "עֲרָכִים", "הַמִּיטַּלְטְלִין", "בִּשְׁלשָׁה.", "וְיֵשׁ", "עֲרָכִים", "שֶׁאֵינָן", "מִיטַּלְטְלִין.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "רִבִּי", "שִׁמְעוֹן", "בַּר", "אַבָּא", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "בָּאוֹמֵר.", "הֲרֵי", "עֶרְכִּי", "עָלַי.", "וּבָא", "לְסַדְּרוֹ", "מִן", "הַקַּרְקַע.", "שָׁמִין", "לוֹ", "בָעֲשָׂרָה.", "מִן", "הַמִּיטַּלְטְלִין.", "שָׁמִין", "לוֹ", "בִּשְׁלשָׁה.", "הָאוֹמֵר.", "הֲרֵי", "עֶרְכִּי", "עָלַי.", "אֵינוֹ", "כָאוֹמֵר.", "דְּמֵי", "שָׂדִי", "עָלַי.", "אֲבָל", "אִם", "אָמַר.", "הֲרֵי", "עָלַי", "מֵאָה", "מְנָה", "לַהֶקְדֵּשׁ.", "שָׁמִין", "לוֹ", "בִּשְׁלשָׁה.", "לִכְשֶׁיַּעֲשִׁיר.", "נִידוֹן", "בְּהֶשֶׂג", "יָד."]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-abba» then decide ((attribution7.drop 46).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בַּר", "אַבָּא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution7.drop 51).take 2 = ["רִבִּי", "חֲנִינָה."]) else
  false

theorem switch (l m t : Nat) (x : appraise «rabbi-yaakov-b-acha» l m t) : (participant «rabbi-shimon-b-abba» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (appraise «rabbi-yaakov-b-acha» (l+1) m (t+10) ∧ appraise «rabbi-yaakov-b-acha» l (m+1) (t+3) ∧ t+10=t+3+7) := by
  refine ⟨by decide, ?_⟩
  unfold appraise at *
  grind

theorem recover (l m t : Nat) (x : appraise «rabbi-yaakov-b-acha» l m t) : (participant «rabbi-shimon-b-abba» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (t-3*(l+m)=7*l ∧ (t=3*(l+m) ↔ l=0)) := by
  refine ⟨by decide, ?_⟩
  unfold appraise at *
  grind

end Talmud.ValuationPanel
