import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PartitionCubitReading
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 5:1:9.
MODELING: Ila’s one-cubit separator and the cited twenty and forty measurements. Test alternative allocations within a combined sixty, taking one cubit from the attributed room. No resolution of the dispute. -/

def allocation (p : Person) (inner : Nat) (outer : Nat) (divider : Nat) := p=«rabbi-ila-jerusalem» ∧ divider=1 ∧ ((inner+divider=20 ∧ outer=40) ∨ (inner=20 ∧ outer+divider=40))

def attribution9 : List String := ["וּבֵינֵיהֶן", "אַמָּה.", "אָמַר", "רִבִּי", "הִילָא.", "זֵיכֶר", "לַדָּבָר.", "כַּהִיא", "דְתַנִּינָן", "תַּמָּן.", "אַמָּה", "טַרַקְסִין.", "עֶשְׂרִים", "אַמָּה", "לְבֵית", "קוֹדֶשׁ", "הַקֳּדָשִׁים.", "מָהוּ", "אַמָּה", "טַרַקְסִין.", "רִבִּי", "יוֹנָה", "בוֹצְרַיָּיא", "אָמַר.", "טִירֶקְסוֹן.", "מַה", "מִבִּפְנִים", "מִבַּחוּץ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "מִן", "מַה", "דִכְתִיב", "וְאַרְבָּעִים", "בָּאַמָּה", "הָיָה", "הַבָּיִת", "הוּא", "הַהֵיכָל", "לִפְנָיי.", "הָדָא", "אָמְרָה.", "מִבִּפְנִים.", "אָמַר", "לֵיהּ", "רִבִּי", "מָנָא.", "וְהָכְתִיב", "וַיַּעַשׂ", "אֶת", "בֵּית", "קוֹדֶשׁ", "הַקֳּדָשִׁים", "עֶשְׂרִים", "אַמָּה.", "הֲוֵי", "מִבַּחוּץ.", "מַה", "טַעֲמֹון", "דְּרַבָּנִן.", "וְהִבְדִּילָה", "הַפָּרֹכֶת", "לָכֶם", "וגו׳.", "מַה", "עֲבַד", "לָהּ", "רִבִּי", "יֹסֵי.", "בֵּין", "קוֹדֶשׁ", "קָדָשִׁים", "שֶׁלְמַעֲלָן", "לַקֹּדֶשׁ", "קָדָשִׁים", "שֶׁלְמַטָּן.", "וְלֵית", "לְרַבָּנִן", "כֵּן.", "אִית", "לָן", "כַּהִיא", "דְּתַנִּינָן.", "וְרוֹשֶׁם", "פִסְיפְּסִין", "מַבְדִּיל", "בָּעֲלִיָיה", "בֵּין", "קוֹדֶשׁ", "לְבֵין", "קוֹדֶשׁ", "הַקָּדָשִׁים."]

def participant (p : Person) : Bool :=
  if p = «rebbi-jonah-from-bostra» then decide ((attribution9.drop 20).take 3 = ["רִבִּי", "יוֹנָה", "בוֹצְרַיָּיא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution9.drop 28).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי."]) else
  if p = «mana-partition-cubit» then decide ((attribution9.drop 46).take 2 = ["רִבִּי", "מָנָא."]) else
  false

theorem sharedClearSpace (inner : Nat) (outer : Nat) (divider : Nat) : (participant «rebbi-jonah-from-bostra» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «mana-partition-cubit» = true) ∧
    (allocation «rabbi-ila-jerusalem» inner outer divider → inner+outer=59) := by
  refine ⟨by decide, ?_⟩
  unfold allocation at *
  grind

theorem determineSide (inner : Nat) (outer : Nat) (divider : Nat) : (participant «rebbi-jonah-from-bostra» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «mana-partition-cubit» = true) ∧
    (allocation «rabbi-ila-jerusalem» inner outer divider → (inner=20 ↔ outer=39)) := by
  refine ⟨by decide, ?_⟩
  unfold allocation at *
  grind

end Talmud.PartitionCubitReading
