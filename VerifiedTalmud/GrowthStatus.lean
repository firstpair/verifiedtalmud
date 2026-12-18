import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GrowthStatus
open Catalog
set_option autoImplicit false

def growth (p : Person) (r g o : Prop) := p=«rav-zera» ∧ ((r → g) ∧ (¬r → g ∧ ¬o))

def attribution7 : List String := ["הֵיךְ", "עֲבִידָא", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רִבִּי", "חֲנִינָה", "תַּשְׁלוּמֵי", "תְרוּמָה", "הֲרֵי", "הֵן", "כִּתְרוּמָה", "לְכָל", "דָּבָר", "אֶלָּא", "שֶׁגִּידוּלֵיהֶן", "חוּלִין.", "גִּידוּלֵי", "תְרוּמָה", "הֲרֵי", "הֵן", "כְּחוּלִין", "לְכָל", "דָּבָר", "אֶלָּא", "שֶׁאֲסוּרִין", "לְזָרִים.", "אָמַר", "רִבִּי", "יוֹסֵי", "וַאֲנָן", "תַּנִּינָן", "תַּרְתֵּיהוֹן", "תַּשְׁלוּמִין", "תְּרוּמָה", "הֲרֵי", "הֵן", "כִּתְרוּמָה", "לְכָל", "דָּבָר", "דְּתַנִּינָן", "אֵינוֹ", "מְשַׁלֵּם", "תְּרוּמָה", "אֶלָּא", "חוּלִין", "מְתוּקָּנִין", "וְהֵן", "נַעֲשִׂין", "תְּרוּמָה.", "אֶלָּא", "שֶׁגִּידוּלֵיהֶן", "חוּלִין", "דְּתַנִּינָן", "גִּידוּלֵי", "תְרוּמָה", "הָא", "גִידוּלֵי", "תַשְׁלוּמִין", "חוּלִין", "גִּידוּלֵי", "תְרוּמָה", "הֲרֵי", "הֵן", "כְּחוּלִין", "לְכָל", "דָּבָר.", "דְּתַנִּינָן", "וְחַיֶיבֶת", "בְלֶקֶט", "וּבְשִׁכְחָה", "וּבְפֵיאָה", "וַעֲנִיֵי", "יִשְׂרָאֵל", "וַעֲנִיֵי", "כֹּהֲנִים", "מְלַקְּטִין", "אֶלָּא", "שֶׁאֲסוּרִין", "לְזָרִים", "דְּתַנִּינָן", "וַעֲנִיֵי", "יִשְׂרָאֵל", "מוֹכְרִין", "אֶת", "שֶׁלָּהֶן", "לַכֹּהֲנִים", "בִּדְמֵי", "תְרוּמָה", "וְהַדָּמִין", "שֶׁלָּהֶן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((attribution7.drop 4).take 3 = ["בְשֵׁם", "רִבִּי", "חֲנִינָה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution7.drop 28).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem outsider (r g o : Prop) (x : growth «rav-zera» r g o) (q : o) : (participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (r ∧ g) := by
  refine ⟨by decide, ?_⟩
  unfold growth at *
  grind

theorem distinguish (g o : Prop) : (participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((growth «rav-zera» True g o ∧ growth «rav-zera» False g o) ↔ g ∧ ¬o) := by
  refine ⟨by decide, ?_⟩
  unfold growth at *
  grind

end Talmud.GrowthStatus
