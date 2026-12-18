import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BetarDiscourses
open Catalog
set_option autoImplicit false

def discourses (p : Person) (r j : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (r=24 ∧ j=60)

def attribution12 : List String := ["וְנִלְכְּדָה", "בֵּיתְתָּר.", "רִבִּי", "הֲוָה", "דְרַשׁ", "עֶשְׂרִין", "וְאַרְבָּעָה", "עוֹבְדִין", "בְּבִּילַּע", "יי", "וְלֹא", "חָמַל.", "וְרִבִּי", "יוֹחָנָן", "דְּרַשׁ", "אֲשִׁיתִּין.", "וְרִבִּי", "יוֹחָנָן", "יְתִיר", "עַל", "רִבִּי.", "אֶלָּא", "עַל", "יְדֵי", "דְּרִבִּי", "הֲוָה", "סְמִיךְ", "לְחֻרְבַּן", "בֵּית", "מוּקְדְּשָׁא", "הֲוָה", "תַמָּן", "סַבִּין", "נְהִירִין", "וַהֲוָה", "דְרַשׁ", "וְאִינּוּן", "בָּכֵיי", "וּמִשְׁתַּתְּקִין", "וְקַיְימִין", "לֹון.", "תַּנֵּי.", "אָמַר", "רִבִּי", "יְהוּדָה", "בֵּירִבִּי", "אִלָעִאי.", "בָּרוּךְ", "רִבִּי", "הָיָה", "דוֹרֵשׁ", "הַקּוֹל", "קוֹל", "יַעֲקֹב", "וְהַיָּדַיִם", "יְדֵי", "עֵשָׂו.", "קוֹלוֹ", "שֶׁלְיַעֲקֹב", "צָוַוח", "מִמָּה", "שֶׁעָשׂוּ", "לוֹ", "יָדָיו", "שֶׁלְעֵשָׂו", "בְּבִיתְתָּר."]

def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((attribution12.drop 2).take 3 = ["רִבִּי", "הֲוָה", "דְרַשׁ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution12.drop 43).take 4 = ["רִבִּי", "יְהוּדָה", "בֵּירִבִּי", "אִלָעִאי."]) else
  if p = «baruch-teacher-of-judah-betar» then decide ((attribution12.drop 47).take 2 = ["בָּרוּךְ", "רִבִּי"]) else
  if p = «jacob» then decide ((attribution12.drop 52).take 2 = ["קוֹל", "יַעֲקֹב"]) else
  if p = «esau» then decide ((attribution12.drop 55).take 2 = ["יְדֵי", "עֵשָׂו."]) else
  false

theorem proportion (r j : Nat) (x : discourses «rabbi-yochanan-b-napacha» r j) : (participant «rabi» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «baruch-teacher-of-judah-betar» = true ∧
     participant «jacob» = true ∧
     participant «esau» = true) ∧
    (2*j=5*r ∧ j-r=36) := by
  refine ⟨by decide, ?_⟩
  unfold discourses at *
  grind

theorem overlap (r j k : Nat) (x : discourses «rabbi-yochanan-b-napacha» r j) (y : k≤r) : (participant «rabi» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «baruch-teacher-of-judah-betar» = true ∧
     participant «jacob» = true ∧
     participant «esau» = true) ∧
    (j-k≥36 ∧ (j-k=36 ↔ k=r)) := by
  refine ⟨by decide, ?_⟩
  unfold discourses at *
  grind

end Talmud.BetarDiscourses
