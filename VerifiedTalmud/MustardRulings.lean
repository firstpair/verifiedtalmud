import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MustardRulings
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 9:1:7.
MODELING: Lakish offers a conditional ruling. Compare to Yohanan’s public ruling for the collective view assuming opposing decisions on identical cases. -/

def offer (p : Person) (brought : Prop) (judah : Prop) := p=«rabbi-shimon-b-lakish» ∧ (brought → judah)

def publicRule (p : Person) (collective : Prop) := p=«rabbi-yochanan-b-napacha» ∧ collective

def different (judah : Prop) (collective : Prop) := ¬(judah ∧ collective)

def attribution7 : List String := ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "הֲוָה", "בְחִיקוֹק", "חָמְתוֹן", "מְגַלְגְּלִין", "בְּהָדֵין", "חַרְדְּלָא", "נְפַל", "מִינֵיהּ", "וְהוּא", "לָא", "נְסַב", "לֵיהּ.", "אֲמַר", "מָאן", "דְּמַיְיתֵי", "לִי", "חַרְדְּלָא", "אֲנָא", "מוֹרֵי", "כְרִבִּי", "יוּדָה.", "אָמַר", "רִבִּי", "בָּא", "בַּר", "זַבְדָּא", "הוֹרֵי", "רִבִּי", "חוֹנִיָּא", "דְמִן", "חַוְורָן", "בְּבֵית", "חַוְורָן", "כְּהָדָה", "דְרִבִּי", "יוּדָה.", "עָאַל", "רִבִּי", "יוֹחָנָן", "וְדָרַשׁ", "לוֹן", "כְּרַבָּנִין", "דְהָכָא", "וּכְרַבָּנִין", "דְּתַמָּן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution7.drop 23).take 2 = ["כְרִבִּי", "יוּדָה."]) else
  if p = «rebbi-abba-b-zavida» then decide ((attribution7.drop 26).take 4 = ["רִבִּי", "בָּא", "בַּר", "זַבְדָּא"]) else
  if p = «rebbi-onias-from-hauran» then decide ((attribution7.drop 31).take 4 = ["רִבִּי", "חוֹנִיָּא", "דְמִן", "חַוְורָן"]) else
  false

theorem commonDecision (brought : Prop) (judah : Prop) (collective : Prop) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rebbi-abba-b-zavida» = true ∧
     participant «rebbi-onias-from-hauran» = true) ∧
    (offer «rabbi-shimon-b-lakish» brought judah → publicRule «rabbi-yochanan-b-napacha» collective → different judah collective → ¬brought) := by
  refine ⟨by decide, ?_⟩
  unfold offer publicRule different at *
  grind

theorem notAnEnactedRuling (brought : Prop) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rebbi-abba-b-zavida» = true ∧
     participant «rebbi-onias-from-hauran» = true) ∧
    (¬brought → offer «rabbi-shimon-b-lakish» brought False ∧ offer «rabbi-shimon-b-lakish» brought True) := by
  refine ⟨by decide, ?_⟩
  unfold offer at *
  grind

end Talmud.MustardRulings
