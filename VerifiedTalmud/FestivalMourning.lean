import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FestivalMourning
open Catalog
set_option autoImplicit false

def remaining (p : Person) (b f r : Nat) := p=«rabbi-elazar-b-pedat» ∧ (b+f≤30 ∧ r+b+f=30)

def attribution5 : List String := ["רִבִּי", "לָעְזָר", "הוֹרִי", "לְשִׁמְעוֹן", "בַּר", "בָּא.", "הָרֶגֶל", "עוֹלֶה", "לְמִנְיַין", "שְׁלֹשִׁים.", "אָמַר", "רִבִּי", "יוֹסֵי.", "אַשְׁכְּחוֹן", "תַּלְתִּין", "קוֹדְמִין", "לְשִׁבְעָה.", "הַקּוֹבֵר", "אֶת", "מֵתוֹ", "שְׁלֹשֶׁת", "יָמִים", "קוֹדֶם", "לָרֶגֶל", "בָּטְלוּ", "מִמֶּנּוּ", "גְּזֵירַת", "שִׁבְעָה.", "לֹא", "אָמַר", "אֶלָּא", "שְׁלֹשָׁה.", "הָא", "שְׁנַיִם", "לֹא.", "הָדָא", "דַתְּ", "אֲמַר", "בֵּינוֹ", "לְבֵין", "עַצְמוֹ.", "אֲבָל", "הָרַבִּים", "אֵין", "הָרַבִּים", "מִתְעַסְּקִין", "עִמּוֹ.", "וְתַנֵּי", "כֵן.", "הַקּוֹבֵר", "אֶת", "מֵתוֹ", "שְׁלֹשֶׁת", "יָמִים", "בְּתוֹךְ", "הָרֶגֶל", "מוֹנֶה", "שִׁבְעָה", "לְאַחַר", "הָרֶגֶל.", "שְׁלֹשָׁה", "יָמִים", "הָרִאשׁוֹנִים", "הָרַבִּים", "מִתְעַסְּקִין", "עִמּוֹ.", "אַרְבָּעָה", "יָמִים", "הָאַחֲרוֹנִים", "אֵין", "הָרַבִּים", "מִתְעַסְּקִין", "עִמּוֹ.", "וּמְלַאכְתּוֹ", "נַעֲשִׂית", "בָּאֲחֵרִים.", "וַעֲבָדָיו", "וּבְהֶמְתּוֹ", "עוֹשִׂין", "בֵּצִינְעָה", "בְמָקוֹם", "אַחֵר.", "מָהוּ", "לְהַרְאוֹת", "לוֹ", "פָנִים.", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "וַהֲלֹא", "אָמְרוּ.", "אֵין", "אֵבֶל", "בַּשַּׁבָּת.", "מִפְּנֵי", "מַה", "אָמְרוּ", "לְהַרְאוֹת", "לוֹ", "פָנִים.", "לֹא", "מִפְּנֵי", "הַכָּבוֹד.", "וְהָכָא", "מִפְּנֵי", "הַכָּבוֹד.", "וִדִכְוָותָהּ.", "יוֹם", "אֶחָד", "לִפְנֵי", "הָרֶגֶל", "בָּטְלוּ", "מִמֶּנּוּ", "גְּזֵירַת", "שְׁנַיִם."]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-abba» then decide ((attribution5.drop 3).take 3 = ["לְשִׁמְעוֹן", "בַּר", "בָּא."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution5.drop 11).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  if p = «rabbi-yaakov-b-idi» then decide ((attribution5.drop 86).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution5.drop 91).take 2 = ["רִבִּי", "חֲנִינָה."]) else
  false

theorem credit (b f r : Nat) (h : remaining «rabbi-elazar-b-pedat» b f r) : (participant «rabbi-shimon-b-abba» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yaakov-b-idi» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (30-b-r=f ∧ (r<30-b ↔ f>0)) := by
  refine ⟨by decide, ?_⟩
  unfold remaining at *
  grind

theorem threshold (f r : Nat) (h : remaining «rabbi-elazar-b-pedat» 2 f r) (k : f>0) : (participant «rabbi-shimon-b-abba» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yaakov-b-idi» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (r<28 ∧ 2+f≥3) := by
  refine ⟨by decide, ?_⟩
  unfold remaining at *
  grind

end Talmud.FestivalMourning
