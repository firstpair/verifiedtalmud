import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 7:1:13. Rabbi Shimon ben Yohai reports Rabbi Tarfon’s analogy from Sabbath to the Day of Atonement.
MODEL: Restrict to the proposed exclusion of monetary liability in the presence of the compared consequence. Distinguish an independent monetary cause from whether payment survives. No decision on the further question.
-/
namespace Talmud.TarfonMonetaryBar
open Catalog

def test (v w : Person) (c m p : Prop) := v=«shimon-bar-yochai» ∧ w=«rabbi-tarfon» ∧ (p ↔ m ∧ ¬c)

def attribution13 : List String := ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "בָּעֵי", "לָוִוין", "וּכְרִיתוּת", "מַה", "אָמְרִין", "בָּהּ", "אִילֵּין", "תַּנָּיֵי.", "אָמַר", "רִבִּי", "יוֹסֵי", "צְרִיכָה", "לְרַבָּנִין.", "אָמַר", "רִבִּי", "יוֹנָה", "וְלָמָּה", "לֹא", "שֶָׁמַע", "לֵיהּ", "מִן", "הָדָא", "דְּתַנִּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי.", "דְּתַנִּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי", "רִבִּי", "טַרְפוֹן", "אוֹמֵר", "נֶאֱמַר", "כָּרֵת", "בְּשַׁבָּת", "וְנֶאֱמַר", "כָּרֵת", "בְּיוֹם", "הַכִּיפּוּרִים.", "מַה", "כָּרֵת", "הָאָמוּר", "בְּשַׁבָּת", "אֵין", "מָמוֹן", "אֶצֶל", "מִיתָה.", "אַף", "כָּרֵת", "הָאָמוּר", "בְּיוֹם", "הַכִּיפּוּרִים", "אֵין", "מָמוֹן", "אֶצֶל", "כָּרֵת.", "אָמַר", "רִבִּי", "מָנָא", "קוֹמֵי", "רִבִּי", "יוֹסֵי", "מַה", "צְרִיכִין", "לֵיהּ", "כְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בְּרַם", "כְּרִבִּי", "יוֹחָנָן", "אִם", "מַכּוֹת", "אֶצֶל", "מִיתָה", "יֵשׁ", "לוֹ", "לֹא", "כָּל", "שֶׁכֵּן", "מָמוֹן", "אֶצֶל", "מַכּוֹת.", "אָמַר", "לֵיהּ", "וְאַף", "כְּרִבִּי", "יוֹחָנָן", "צְרִיכָה", "לֵיהּ.", "אִיתְפַּלְּגוּן", "הַשּׁוֹחֵט", "אוֹתוֹ", "וְאֶת", "בְּנוֹ", "לְשׁוּם", "עֲבוֹדָה", "זָרָה.", "רִבִּי", "יוֹחָנָן", "אָמַר", "אִם", "הִתְרוּ", "בוֹ", "לְשׁוּם", "אוֹתוֹ", "וְאֶת", "בְּנוֹ", "לוֹקֶה.", "לְשֵׁם", "עֲבוֹדָה", "זָרָה", "הָיָה", "נִסְקָל.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "וַאֲפִילוּ", "הִתְרוּ", "בוֹ", "לְשׁוּם", "אוֹתוֹ", "וְאֶת", "בְּנוֹ", "אֵינוֹ", "לוֹקֶה.", "מֵאַחַר", "שֶׁאִילּוּ", "הִתְרוּ", "בוֹ", "לְשֵׁם", "עֲבוֹדָה", "זָרָה", "הָיָה", "נִסְקָל.", "הָכָא", "שְׁנֵי", "דְבָרִים.", "וְהָכָא", "דָבָר", "אֶחָד."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((attribution13.drop 0).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution13.drop 12).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-yonah» then decide ((attribution13.drop 18).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «mana-terumot-payment» then decide ((attribution13.drop 64).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution13.drop 72).take 4 = ["כְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution13.drop 76).take 3 = ["בְּרַם", "כְּרִבִּי", "יוֹחָנָן"]) else
  false

theorem criterion (c m p : Prop) (q : test «shimon-bar-yochai» «rabbi-tarfon» c m p) (h : m) :
    (participant «rabbi-yehudah-b-pazi» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «mana-terumot-payment» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((¬p ↔ c) ∧ ¬test «shimon-bar-yochai» «rabbi-tarfon» (¬c) m p) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shimon-bar-yochai»,«rabbi-tarfon»] at * <;> grind

theorem boundary (c m : Prop) :
    (participant «rabbi-yehudah-b-pazi» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «mana-terumot-payment» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((test «shimon-bar-yochai» «rabbi-tarfon» c m False ∧ test «shimon-bar-yochai» «rabbi-tarfon» (¬c) m False) ↔ ¬m) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shimon-bar-yochai»,«rabbi-tarfon»] at * <;> grind

end Talmud.TarfonMonetaryBar
