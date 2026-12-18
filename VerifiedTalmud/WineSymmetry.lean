import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WineSymmetry
open Catalog
set_option autoImplicit false

def heave (p : Person) (w v a : Prop) := p=«rabbi-yishmael-b-yose» ∧ ((a ↔ w) ∧ (¬a → v) ∧ (a → v))

def attribution5 : List String := ["מַתְנִיתִין", "דְּרִבִּי", "יִשְׁמָעֵאל", "בֵּי", "רִבִּי", "יוֹסֵי.", "דְּאָמַר", "רִבִּי", "יִשְׁמָעֵאל", "בֵּי", "רִבִּי", "יוֹסֵי", "מִשּׁוּם", "אָבִיו", "תּוֹרְמִין", "מִן", "הַיַּיִן", "עַל", "הַחוֹמֶץ", "אֲבָל", "לֹא", "מִן", "הַחוֹמֶץ", "עַל", "הַיַּיִן.", "עָבַר", "וְתָרַם", "תְּרוּמָתוֹ", "תְרוּמָה.", "רִבִּי", "אוֹמֵר", "יַיִן", "וְחוֹמֶץ", "שְׁנֵי", "מִינִין", "אֵין", "תּוֹרְמִין", "וְלֹא", "מְעַשְּׂרִין", "מִזֶּה", "עַל", "זֶה.", "אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "מִסְתַּבְּרָה", "יוֹדֶה", "רִבִּי", "לִדְבַר", "תּוֹרָה.", "מַה", "טַעֲמָא", "דְרִבִּי", "שֶׁאִם", "אוֹמֵר", "אַתְּ", "כֵּן", "שֶׁמּוּתָּר", "לִתְרוֹם", "מִן", "הַיַּיִן", "עַל", "הַחוֹמֶץ", "אַף", "הוּא", "סָבַר", "מֵימַר", "שֶׁמּוּתָּר", "לִתְרוֹם", "חוֹמֶץ", "עַל", "הִיַּיִן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((attribution5.drop 10).take 4 = ["רִבִּי", "יוֹסֵי", "מִשּׁוּם", "אָבִיו"]) else
  if p = «rabi» then decide ((attribution5.drop 29).take 2 = ["רִבִּי", "אוֹמֵר"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution5.drop 43).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  false

theorem asymmetry (w v a : Prop) (h : heave «rabbi-yishmael-b-yose» w v a) : (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    (v ∧ (heave «rabbi-yishmael-b-yose» (¬w) v (¬a))) := by
  refine ⟨by decide, ?_⟩
  unfold heave at *
  grind

theorem inference (v a : Prop) : (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    ((heave «rabbi-yishmael-b-yose» True v a ∨ heave «rabbi-yishmael-b-yose» False v a) ↔ v) := by
  refine ⟨by decide, ?_⟩
  unfold heave at *
  grind

end Talmud.WineSymmetry
