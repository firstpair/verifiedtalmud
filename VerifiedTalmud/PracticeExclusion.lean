import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PracticeExclusion
open Catalog
set_option autoImplicit false

def excluded (p : Person) (h a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (h → ¬a)

def attribution4 : List String := ["אִית", "תַּנָּיֵי", "תַנֵּי", "וּמַחֲלִיף.", "רִבִּי", "חֲנַנָיָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "כְּמַתְנִיתָן.", "רִבִּי", "שְׁמוּאֵל", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כָּל", "שֶׁהוּא", "מְרַפֵּא", "אֵין", "בּוֹ", "מִשּׁוּם", "דַּרְכֵי", "הָאֱמֹרִי.", "דרגי", "דרגיבת.", "מִשּׁוּם", "דַּרְכֵי", "הָאֱמֹרִי.", "רִבִּי", "יְהוּדָה", "אָמַר.", "מִשּׁוּם", "דָּגוֹן", "עֲבוֹדָה", "זָרָה.", "וְרֹאשׁ", "דָּגוֹן", "וּשְׁתֵּי", "כַּפּוֹת", "יָדָיו.", "דונו", "דני.", "מִשֵּׁם", "דַּרְכֵי", "הָאֱמֹרִי.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "מִשֵּׁם", "דָּן", "עֲבוֹדָה", "זָרָה.", "וְאָמְרוּ", "חֵי", "אֱלֹהֶיךָ", "דָּן.", "לָאו", "לָאו.", "מִשּׁוּם", "דַּרְכֵי", "הָאֱמֹרִי.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "מִשֵּׁם", "עֲבוֹדָה", "זָרָה.", "וַיֹּאמְרוּ", "לָאֵל", "סוּר", "מִמֶּנּוּ", "וְדַעַת", "דְּרָכֶיךָ", "לֹא", "חָפָצְנוּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((attribution4.drop 4).take 2 = ["רִבִּי", "חֲנַנָיָה"]) else
  if p = «rebbi-samuel» then decide ((attribution4.drop 10).take 2 = ["רִבִּי", "שְׁמוּאֵל"]) else
  if p = «rabbi-abahu» then decide ((attribution4.drop 12).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution4.drop 30).take 3 = ["רִבִּי", "יְהוּדָה", "אָמַר."]) else
  if p = «amos» then decide ((attribution4.drop 54).take 4 = ["וְאָמְרוּ", "חֵי", "אֱלֹהֶיךָ", "דָּן."]) else
  if p = «book-of-job» then decide ((attribution4.drop 69).take 4 = ["וַיֹּאמְרוּ", "לָאֵל", "סוּר", "מִמֶּנּוּ"]) else
  false

theorem inverse (h a : Prop) (x : excluded «rabbi-yochanan-b-napacha» h a) (y : a) : (participant «rabbi-chanina-b-chama» = true ∧
     participant «rebbi-samuel» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «amos» = true ∧
     participant «book-of-job» = true) ∧
    (¬h ∧ ¬excluded «rabbi-yochanan-b-napacha» True a) := by
  refine ⟨by decide, ?_⟩
  unfold excluded at *
  grind

theorem openCase (a : Prop) : (participant «rabbi-chanina-b-chama» = true ∧
     participant «rebbi-samuel» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «amos» = true ∧
     participant «book-of-job» = true) ∧
    ((excluded «rabbi-yochanan-b-napacha» True a ∧ excluded «rabbi-yochanan-b-napacha» False a) ↔ ¬a) := by
  refine ⟨by decide, ?_⟩
  unfold excluded at *
  grind

end Talmud.PracticeExclusion
