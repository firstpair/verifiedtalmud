import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MustardReason
open Catalog
set_option autoImplicit false

def consistent (p : Person) (e w s : Prop) := p=«rav-chisda» ∧ ((e → s) ∧ (w → ¬s))

def attribution9 : List String := ["מִשּׁוּם", "אַרְבָּעָה", "זְקֵינִים", "אָמְרוּ", "כָּל", "הַנֶּאֱכַל", "עִירוּבוֹ", "בָּרִאשׁוֹן", "הֲרֵי", "הוּא", "כִבְנֵי", "עִירוֹ", "בַשֵּׁינִי.", "רַב", "הוּנָא", "בְשֵׁם", "רַב", "הֲלָכָה", "כְאַרְבָּעָה", "זְקֵנִים.", "רַב", "חִסְדָּא", "בְּעֵי", "מִחְלְפָה", "שִׁיטָּתֵיהּ", "דְּרַב.", "תַּמָּן", "הוּא", "עֲבַד", "לָהּ", "שְׁתֵי", "קְדוּשׁוֹת.", "וָכָא", "הוּא", "עֲבַד", "לָהּ", "קְדוּשָׁה", "אַחַת.", "דְּאִיתְפַּלְּגוּן", "שְׁיֵרֵי", "פְּתִילָה", "שְׁיֵרֵי", "מְדוּרָה", "שְׁיֵרֵי", "שֶׁמֶן", "שֶׁכָּבוּ", "בְשַׁבָּת", "מַהוּ", "לְהַדְלִיקָן", "בְּיוֹם", "טוֹב.", "רַב", "וְרִבִּי", "חֲנִינָא", "תְּרֵיהוֹן", "אָמְרִין", "אָסוּר.", "וְרִבִּי", "יוֹחָנָן", "אָמַר", "מוּתָּר.", "אָמַר", "רִבִּי", "מָנָא", "קוֹמֵי", "רִבִּי", "יוּדָן", "מַה", "אַפְּכָה", "לָהּ", "פְּתִילָה", "גַּבֵּי", "בֵּיצָה", "אָמַר", "לֵיהּ", "מִן", "מָה", "דַאֲנָן", "חָמֵיי", "רַבָּנִין", "מְדַמֵּיי", "לָהּ", "הָדָא", "אָמְרָה", "הִיא", "הָדָא", "הִיא", "הָדָא."]

def participant (p : Person) : Bool :=
  if p = «rav-huna» then decide ((attribution9.drop 13).take 2 = ["רַב", "הוּנָא"]) else
  if p = «rav» then decide ((attribution9.drop 15).take 2 = ["בְשֵׁם", "רַב"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution9.drop 52).take 2 = ["וְרִבִּי", "חֲנִינָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution9.drop 57).take 2 = ["וְרִבִּי", "יוֹחָנָן"]) else
  if p = «mana-wick-and-egg» then decide ((attribution9.drop 62).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rabbi-yudan» then decide ((attribution9.drop 65).take 2 = ["רִבִּי", "יוּדָן"]) else
  false

theorem challenge (e w s : Prop) (x : consistent «rav-chisda» e w s) : (participant «rav-huna» = true ∧
     participant «rav» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «mana-wick-and-egg» = true ∧
     participant «rabbi-yudan» = true) ∧
    (¬(e ∧ w) ∧ (e → ¬w)) := by
  refine ⟨by decide, ?_⟩
  unfold consistent at *
  grind

theorem remove (e w : Prop) : (participant «rav-huna» = true ∧
     participant «rav» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «mana-wick-and-egg» = true ∧
     participant «rabbi-yudan» = true) ∧
    ((consistent «rav-chisda» e w True ∨ consistent «rav-chisda» e w False) ↔ ¬(e ∧ w)) := by
  refine ⟨by decide, ?_⟩
  unfold consistent at *
  grind

end Talmud.MustardReason
