import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DelayedConsent
open Catalog
set_option autoImplicit false

def period (p : Person) (n : Nat) (a s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((s ↔ 12≤n ∧ ¬a))

def attribution6 : List String := ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "עֲקִיבָה", "לְאֵי", "זֶה", "דָבָר", "נֶאֱמַר", "תּוֹשָׁב", "וְשָׂכִיר", "בַּתְּרוּמָה.", "כְּהַהִיא", "דְאָמַר", "רִבִּי", "אִילָא", "בְשֵׁם", "רִבִּי", "יָסָא.", "הַלּוֹקֵחַ", "עֲבָדִים", "עֲרֵילִים", "מִן", "הַגּוֹי", "עַל", "מְנָת", "לְמוֹהֲלָן.", "רִבִּי", "יָסָא", "בְשֵּׁם", "רִבִּי", "יוֹחָנָן", "שִׁמְעוֹן", "בַּר", "בָּא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "הַלּוֹקֵחַ", "עֲבָדִים", "עֲרֵילִים", "מִן", "הַגּוֹי", "עַל", "מְנָת", "לְמוֹהֲלָן", "אֲפִילוּ", "מָלָן", "לֹא", "יֹאכְלוּ", "בַתְּרוּמָה.", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "שִׁמְעוֹן", "בַּר", "בָּא", "בְשֵׁם", "רִבִּי", "יוֹחָנָָן.", "הַלּוֹקֵחַ", "עֲבָדִים", "מִן", "הַגּוֹי", "עַל", "מְנָת", "לְמוֹהֲלָן", "וְחָזְרוּ", "בָהֶן", "מְגַלְגֵּל", "עִמָּהֶן", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ.", "אִם", "קִיבְּלוּ", "עֲלֵיהֶן", "הֲרֵי", "יָפֶה", "וְאִם", "לָאו", "מוּתָּר", "לְמוֹכְרָן", "לְגוֹי.", "רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "מַעֲשֶׂה", "בְאֶחָד", "שֶׁלָּקַח", "עִיר", "אֶחָד", "שֶׁלָּעֲבָדִים", "עֲרֵלִים", "מִן", "הַגּוֹי", "עַל", "מְנָת", "לְמוֹהֲלָן", "וְחָזְרוּ", "בָהֶן.", "אָתָא", "שָׁאַל", "לְרַבָּנִין.", "אָמְרוּ", "לֵיהּ.", "גַּלְגֵּל", "עִמָּהֶן", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ.", "אִם", "קִיבְּלוּ", "עֲלֵיהֶן", "הֲרֵי", "יָפֶה", "וְאִם", "לָאו", "הַכֹּל", "כְּמִנְהַג", "הַמְדִינָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((attribution6.drop 2).take 2 = ["דְּרִבִּי", "עֲקִיבָה"]) else
  if p = «rabbi-ila-jerusalem» then decide ((attribution6.drop 13).take 2 = ["רִבִּי", "אִילָא"]) else
  if p = «rabbi-assi» then decide ((attribution6.drop 13).take 5 = ["רִבִּי", "אִילָא", "בְשֵׁם", "רִבִּי", "יָסָא."]) else
  if p = «rabbi-shimon-b-abba» then decide ((attribution6.drop 50).take 8 = ["רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "שִׁמְעוֹן", "בַּר", "בָּא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution6.drop 50).take 3 = ["רִבִּי", "יוֹסֵי", "בְשֵׁם"]) else
  if p = «rabbi-yitzhak-b-nahman» then decide ((attribution6.drop 85).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution6.drop 90).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  false

theorem elapsed (n k : Nat) (a : Prop) (h : n<12) : (participant «rabbi-akiva» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-shimon-b-abba» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yitzhak-b-nahman» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    ((period «rabbi-yochanan-b-napacha» (n+k) a True ↔ 12-n≤k ∧ ¬a)) := by
  refine ⟨by decide, ?_⟩
  unfold period at *
  grind

theorem loss (n k : Nat) (a b : Prop) (x : period «rabbi-yochanan-b-napacha» n a True) (y : period «rabbi-yochanan-b-napacha» (n+k) b False) : (participant «rabbi-akiva» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-shimon-b-abba» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yitzhak-b-nahman» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    (¬a ∧ b ∧ 12≤n) := by
  refine ⟨by decide, ?_⟩
  unfold period at *
  grind

end Talmud.DelayedConsent
