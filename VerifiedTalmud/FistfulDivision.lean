import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FistfulDivision
open Catalog
set_option autoImplicit false

def parts (p : Person) (a b n : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (0<n ∧ n≤a ∧ n≤b)

def attribution6 : List String := ["תָרַם", "(חֶצְיָים)", "[חֶצְיָיהּ].", "תַּפְלוּגְתָא", "דְרִבִּי", "יוֹחָנַן", "וּדְרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "דְּאָמַר", "רִבִּי", "יוֹחָנָן.", "קוֹמֶץ", "שֶׁקָּדַשׁ", "בְּכֶלִי", "וְהִקְטִירוֹ", "אֲפִילוּ", "שׁוּמְשְׁמִין", "יָצָא.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר.", "מַתְנִיתָה", "לֹא", "אָמְרָה", "כֵן", "אֶלָּא", "הִקְטִיר", "בְקוּמְצוֹ", "פַּעֲמַיִם", "כְּשֵׁירָה.", "רִבִּי", "חָמָא", "בַּר", "עוּקְבָּה", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "אֵין", "קְמִיצָה", "פָחוּת", "מִשְּׁנֵי", "זֵתִים.", "וְאֵין", "הַקְטָרָה", "פְחוּתָה", "(מִקּוֹמֶץ)", "[מִכְּזַיִת].", "רִבִּי", "יִצְחָק", "בֵּירִבִּי", "אֶלְעָזָר", "שָׁאַל.", "מֵעַתָּה", "כֹהֵן", "שֶׁאֵין", "יָדוֹ", "מַחֲזֶקֶת", "כִּשְׁנֵי", "זֵיתִים", "פָּסוּל", "מִן", "הָעֲבוֹדָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution6.drop 10).take 3 = ["דְּאָמַר", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rebbi-hamai-b-uqba» then decide ((attribution6.drop 34).take 4 = ["רִבִּי", "חָמָא", "בַּר", "עוּקְבָּה"]) else
  if p = «rabbi-yitzhak-b-elazar» then decide ((attribution6.drop 53).take 4 = ["רִבִּי", "יִצְחָק", "בֵּירִבִּי", "אֶלְעָזָר"]) else
  false

theorem minimum (a b n : Nat) (x : parts «rabbi-yehoshua-b-levi» a b n) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-hamai-b-uqba» = true ∧
     participant «rabbi-yitzhak-b-elazar» = true) ∧
    (2*n≤a+b ∧ (a+b=2*n ↔ a=n ∧ b=n)) := by
  refine ⟨by decide, ?_⟩
  unfold parts at *
  grind

theorem transfer (a b n k : Nat) (x : parts «rabbi-yehoshua-b-levi» a b n) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-hamai-b-uqba» = true ∧
     participant «rabbi-yitzhak-b-elazar» = true) ∧
    ((parts «rabbi-yehoshua-b-levi» (a+k) (b-k) n ↔ k≤b-n)) := by
  refine ⟨by decide, ?_⟩
  unfold parts at *
  grind

end Talmud.FistfulDivision
