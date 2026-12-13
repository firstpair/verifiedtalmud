import VerifiedTalmud.Catalog
/-! 1:2:7. Isolate the concern that invalidated bread still bears second-tithe sanctity. The proposed purchase distinction has an effect only if purchase removes that status and the blood is spilled. An uneventful division leaves the risk unobserved however the grain was obtained. To distinguish the two theories of release one needs both purchase and the adverse event. -/
namespace Talmud.ManaAndTheBreadAtRisk
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "הָא", "כָּל", "אִילֵּין", "מִילַּיָיא", "אֲנָן", "מָרִין", "וּמַתְנִיתָא", "מְסַיְיעָא", "לְרִבִּי", "זְעִירָא.", "לֹא", "יָבִיא", "מֵחִיטֵּי", "מַעֲשֵׂר", "שֵׁינִי", "אֶלָּא", "מִמָּעוֹת", "מַעֲשֵׂר", "שֵׁינִי.", "מַה", "בֵּין", "חִטִּים", "וּמַה", "בֵּין", "מָעוֹת.", "אֶלָּא", "בִּלְקִיחָתָהּ", "פָּקְעָה", "מִמֶּנָּהּ", "קְדוּשַּׁת", "מַעֲשֵׂר.", "אָמַר", "רִבִּי", "חִינְנָא", "קוֹמֵי", "רִבִּי", "מָנָא", "וְיָבִיא", "מִן", "הַחִיטִּים", "הַתְּרוּמָה", "לַכֹּהֵן", "וְהַשְׁאָר", "לַבְּעָלִין", "מִפְּנֵי", "מָה", "אֵינוֹ", "מֵבִיא.", "אָמַר", "לֵיהּ", "הַגַּע", "עַצְמָךְ", "שֶׁנִּשְׁפַּךְ", "הַדָּם", "לֹא", "נִפְסַל", "הַלֶּחֶם."]

def atRisk (purchased released spill : Bool) := spill && !(purchased && released)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mana-(ii)» then decide ((words.drop 38).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rav-zera» then decide ((words.drop 12).take 1 = ["זְעִירָא."]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 13).take 9 = ["לֹא", "יָבִיא", "מֵחִיטֵּי", "מַעֲשֵׂר", "שֵׁינִי", "אֶלָּא", "מִמָּעוֹת", "מַעֲשֵׂר", "שֵׁינִי."] ∧
     (words.drop 29).take 5 = ["בִּלְקִיחָתָהּ", "פָּקְעָה", "מִמֶּנָּהּ", "קְדוּשַּׁת", "מַעֲשֵׂר."] ∧
     (words.drop 55).take 2 = ["שֶׁנִּשְׁפַּךְ", "הַדָּם"]) ∧
    (atRisk false r s ≠ atRisk true r s ↔ r = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (p s : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 22).take 6 = ["מַה", "בֵּין", "חִטִּים", "וּמַה", "בֵּין", "מָעוֹת."] ∧
     (words.drop 43).take 4 = ["הַתְּרוּמָה", "לַכֹּהֵן", "וְהַשְׁאָר", "לַבְּעָלִין"] ∧
     (words.drop 57).take 3 = ["לֹא", "נִפְסַל", "הַלֶּחֶם."]) ∧
    (atRisk p true s ≠ atRisk p false s ↔ p = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.ManaAndTheBreadAtRisk
