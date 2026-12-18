import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FodderDivision
open Catalog
set_option autoImplicit false

def separate (p : Person) (o t l : Prop) := p=«rabbi-meir» ∧ ((o → l) ∧ (l → o ∨ t) ∧ (t → l))

def attribution10 : List String := ["רִבִּי", "זְעִירָא", "בְשֵׁם", "רִבִּי", "אֶלְעָזָר", "רִבִּי", "מֵאִיר", "וְרִבִּי", "יְהוּדָה", "שְׁנֵיהֶם", "אָמְרוּ", "דָבָר", "אֶחָד.", "כְּמָה", "דְּרִבִּי", "מֵאִיר", "אָמַר", "הַקּוֹצֵר", "לְשַׁחַת", "מַפְסִיק", "כֵּן", "רִבִּי", "יְהוּדָה", "אָמַר", "הַקּוֹצֵר", "לְשַׁחַת", "מַפְסִיק.", "כְּמָה", "דְּרִבִּי", "יוּדָה", "אָמַר", "חִיּוּב", "בְּפֵיאָה", "מַפְסִיק", "כֵּן", "רִבִּי", "מֵאִיר", "אוֹמֵר", "חִיּוּב", "בְּפֵיאָה", "מַפְסִיק.", "וְהָא", "אַשְׁכְּחִנָן", "דְּרִבִּי", "מֵאִיר", "אוֹמֵר", "חִיּיוּב", "בְּפֵיאָה", "מַפְסִיק", "כְּהָדָא", "דְּתַנִּי", "אָכְלָהּ", "גּוֹבַיי", "קִירְסְמוּהָ", "נְמָלִים", "שִׁבַּרְתָּהּ", "הָרוּחַ", "אוֹ", "בְהֵמָה", "פְטוּרָה.", "הַכֹּל", "מוֹדִין", "אִם", "חָרַשׁ", "מַפְסִיק.", "אִם", "לֹא", "חָרַשׁ", "אֵינוֹ", "מַפְסִיק.", "מָנֵי", "הַכֹּל", "מוֹדִין", "לֹא", "רִבִּי", "מֵאִיר", "אָמַר", "מִפְּנֵי", "שֶׁהוּא", "פְּטוֹר", "פֵּיאָה.", "אֲבָל", "אִם", "הָיָה", "חַיָיב", "אֲפִילוּ", "לֹא", "חָרַשׁ", "מַפְסִיק.", "כַּיי", "דְּתַנֵּינָן", "תַּמָּן", "אָמַר", "רִבִּי", "יוּדָן", "אֵימָתַי", "בִּזְמָן", "שֶׁהִתְחִיל", "עַד", "שֶׁלֹּא", "הֵבִיא", "שְׁלִישׁ", "אֲבָל", "אִם", "הֵבִיא", "שְׁלִישׁ", "אָסוּר", "לִקְצוֹר.", "יִקְצוֹר", "חַיָיב", "בְּפֵיאָה.", "וְדָבָר", "שֶׁהוּא", "חִיּוּב", "פֵּיאָה", "מַפְסִיק."]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution10.drop 0).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution10.drop 3).take 2 = ["רִבִּי", "אֶלְעָזָר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution10.drop 7).take 2 = ["וְרִבִּי", "יְהוּדָה"]) else
  false

theorem diagnose (o t l a b : Prop) (x : separate «rabbi-meir» o t l) (y : separate «rabbi-meir» a t b) (h : ¬t) : (participant «rav-zera» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    ((l ↔ o) ∧ ((l ↔ b) ↔ (o ↔ a))) := by
  refine ⟨by decide, ?_⟩
  unfold separate at *
  grind

theorem plough (o l : Prop) : (participant «rav-zera» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    ((separate «rabbi-meir» o True l ∧ ¬separate «rabbi-meir» o False l) ↔ ¬o ∧ l) := by
  refine ⟨by decide, ?_⟩
  unfold separate at *
  grind

end Talmud.FodderDivision
