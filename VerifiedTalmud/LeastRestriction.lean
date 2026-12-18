import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LeastRestriction
open Catalog
set_option autoImplicit false

def priority (t h c s : Nat) := (t<h ∧ s<c)

def attribution2 : List String := ["הלכה:", "מְנַיִין", "שֶׁמַּאֲכִילִין", "אוֹתוֹ", "דְּבֵילָה", "וְצִימּוּקִין", "שֶׁלְתְּרוּמָה.", "מִן", "הָדָא", "וַיִּתְּנוּ", "לוֹ", "פֶלַח", "דְּבֵילָה", "וּשְׁנֵי", "צִימּוּקִים.", "רִבִּי", "חוּנָה", "אָמַר.", "עֶשְׂרִים", "וְאַרְבָּעָה", "עֶשְׂרוֹנוֹת", "שֶׁאָכַל", "דָּוִד", "בְּרַעֲבוֹן", "אֲכָלָן.", "רִבִּי", "יוֹחָנָן", "מַטְּתֵיהּ", "כֵּן", "וַאֲכַל", "מַה", "דְאַשְׁכַּח", "קֳדָמוֹי.", "וְקָרוּן", "עֲלוֹי", "הַחָכְמָה", "תְּחַיֶּה", "בְעָלֶיהָ.", "תַּנֵּי.", "מַאֲכִילִין", "אוֹתוֹ", "אֶת", "הַכֹּל", "בְּקַל.", "נְבִילָה", "וּתְרוּמָה", "מַאֲכִילִין", "אוֹתוֹ", "מִתְּרוּמָה.", "טֵבֵל", "וּשְׁבִיעִית", "מַאֲכִילִין", "אוֹתוֹ", "שְׁבִיעִית.", "חַלָּה", "וְעָרְלָה", "צְרִיכָה.", "אָמַר", "רִבִּי", "יוֹסֵה.", "קְשִׁיתָהּ", "קּוֹמֵי", "רִבִּי", "בָּא.", "תְּרוּמָה", "בָּעֲוֹן", "מִיתָה.", "וּנְבִילָה", "בְלֹא", "תַעֲשֶׂה.", "וְאַתְּ", "אָמַר", "הָכֵין.", "כְּמָאן", "דְּאָמַר.", "מֵאֵילֵיהֶן", "קִיבְּלוּ", "עֲלֵיהֶן", "אֶת", "הַמַּעְשְׂרוֹת."]

def participant (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((attribution2.drop 15).take 2 = ["רִבִּי", "חוּנָה"]) else
  if p = «king-david» then decide ((attribution2.drop 22).take 1 = ["דָּוִד"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution2.drop 25).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution2.drop 58).take 2 = ["רִבִּי", "יוֹסֵה."]) else
  if p = «rabbi-abba» then decide ((attribution2.drop 62).take 2 = ["רִבִּי", "בָּא."]) else
  false

theorem independent (t h c s : Nat) (x : priority t h c s) : (participant «rebbi-huna» = true ∧
     participant «king-david» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-abba» = true) ∧
    (¬priority h t c s ∧ ¬priority t h s c) := by
  refine ⟨by decide, ?_⟩
  unfold priority at *
  grind

theorem openPair (k : Nat) : (participant «rebbi-huna» = true ∧
     participant «king-david» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-abba» = true) ∧
    (priority k (k+1) (k+3) (k+2) ∧ priority (k+2) (k+3) (k+1) k) := by
  refine ⟨by decide, ?_⟩
  unfold priority at *
  grind

end Talmud.LeastRestriction
