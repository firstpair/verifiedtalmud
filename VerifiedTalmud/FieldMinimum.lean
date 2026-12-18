import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FieldMinimum
open Catalog
set_option autoImplicit false

def floorMet (p : Person) (u v : Nat) := p=«rebbi-mana-b-tanhum» ∧ (0<u ∧ u≤v)

def attribution5 : List String := ["רִבִּי", "יָסָא", "בְּשֵׁם", "רִבִּי", "מָנָא", "בַּר", "תַנְחוּם", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "אֵין", "קַרְקַע", "נִקְנֶה", "בְּפָחוֹת", "מִשָּׁוֶה", "פְרוּטָה.", "מַה", "טַעֲמָא.", "שָׂדוֹת", "בַּכֶּסֶף", "יִקְנוּ.", "וּפְלִיג", "עַל", "הַהִיא", "דְאָמַר", "רִבִּי", "חֲנִינָה.", "כָּל", "שְׁקָלִים", "שֶׁכְּתוּבִים", "בַּתּוֹרָה", "סְלָעִים.", "וּבַנְּבִיאִים", "לִיטְרִין.", "וּבַכְּתוּבִים", "קִינְטֵירִין.", "חוּץ", "מִשִּׁיקְלֵי", "עֶפְרוֹן.", "מַה", "טַעֲמָא.", "בְּכֶסֶף", "מָלֵא", "יִתְּנֶנָּה", "לִי.", "וְלֹא", "דַמְיָיא.", "תַּמָּן", "כְּתִיב", "כֶּסֶף", "וְהָכָא", "כְּתִיב", "שְׁקָלִים.", "הָתִיבוּן.", "הֲרֵי", "אוֹנֵס.", "הֲרֵי", "אֵין", "כָּתוּב", "כָּאן", "אֶלָּא", "כֶּסֶף", "וְאַתְּ", "אָמַר", "שְׁקָלִים."]

def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((attribution5.drop 0).take 2 = ["רִבִּי", "יָסָא"]) else
  if p = «rabbi-abahu» then decide ((attribution5.drop 7).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution5.drop 10).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution5.drop 27).take 2 = ["רִבִּי", "חֲנִינָה."]) else
  if p = «efron» then decide ((attribution5.drop 40).take 1 = ["עֶפְרוֹן."]) else
  if p = «jeremiah» then decide ((attribution5.drop 20).take 3 = ["שָׂדוֹת", "בַּכֶּסֶף", "יִקְנוּ."]) else
  if p = «abraham» then decide ((attribution5.drop 43).take 4 = ["בְּכֶסֶף", "מָלֵא", "יִתְּנֶנָּה", "לִי."]) else
  false

theorem shortfall (u v d : Nat) (s : v<u) : (participant «rabbi-assi» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «efron» = true ∧
     participant «jeremiah» = true ∧
     participant «abraham» = true) ∧
    (floorMet «rebbi-mana-b-tanhum» u (v+d) ↔ u-v≤d) := by
  refine ⟨by decide, ?_⟩
  unfold floorMet at *
  grind

theorem aggregate (u a b : Nat) (h : 0<u) (s : ¬floorMet «rebbi-mana-b-tanhum» u a) (t : ¬floorMet «rebbi-mana-b-tanhum» u b) : (participant «rabbi-assi» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «efron» = true ∧
     participant «jeremiah» = true ∧
     participant «abraham» = true) ∧
    (floorMet «rebbi-mana-b-tanhum» u (a+b) ↔ u-b≤a ∧ a+b<2*u) := by
  refine ⟨by decide, ?_⟩
  unfold floorMet at *
  grind

end Talmud.FieldMinimum
