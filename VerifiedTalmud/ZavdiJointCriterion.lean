import VerifiedTalmud.Catalog
/-! 5:4:6. Compare joint satisfaction of liability outside and indispensability for atonement with permitting either feature to support inclusion. Receiving and carrying fail the outside test. Burning the portions fails the atonement test. A disjunction would include both profiles. -/
namespace Talmud.ZavdiJointCriterion
open Catalog

def words : List String := ["רַבָּנִין", "דְּקַיְסָרִין", "בְּעַיָין.", "יָכוֹל", "הַמְקַבֵּל", "וְהַמְהַלֵּךְ", "עַל", "חָמֵץ", "יְהֵא", "חַיָיב.", "תַּלְמוּד", "לוֹמַר", "זֶבַח.", "מַה", "זְבִיחָה", "מְיוּחֶדֶת", "שֶׁחַיָיבִין", "עָלֶיהָ", "בַחוּץ.", "יָצָא", "הַמְקַבֵּל", "וְהַמְהַלֵּךְ", "שֶׁאֵין", "חַיָיבִין", "עָלֶיהֶן", "בַּחוּץ.", "יָכוֹל", "הַמַּקְטִיר", "אֵימוֹרִים", "עַל", "חָמֵץ", "יְהֵא", "חַיָיב.", "תַּלְמוּד", "לוֹמַר", "וְכִפֵּר.", "מַה", "זְרִיקָה", "מְיוּחֶדֶת", "שֶׁהִיא", "מְעַכֶּבֶת", "אֶת", "הַכַּפָּרָה.", "יָצְאוּ", "הֶקְטֵר", "אֵימוֹרִין", "שֶׁאֵינָן", "מְעַכְּבִין", "אֶת", "הָכַּפָּרָה.", "רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹסֵה.", "עַד", "דְּאַתְּ", "דַּיִין", "לָהּ", "לִפְטוֹר.", "דּוֹנָהּ", "לְחִיּוּב.", "יָכוֹל", "הַמְקַבֵּל", "וְהַמְהַלֵּךְ", "עַל", "חָמֵץ", "יְהֵא", "פָטוּר.", "תַּלְמוּד", "לוֹמַר", "זֶבַח.", "מַה", "זְבִיחָה", "מְיוּחֶדֶת", "שֶׁחַיָיבִין", "עָלֶיהָ", "בַחוּץ.", "אַף", "אֲנִי", "אַרְבֶּה", "הֶקְטֵר", "אֵימוֹרִין", "שֶׁחַיָיבִין", "עָלֶיהֶן", "בַּחוּץ.", "יָכוֹל", "הַמַּקְטִיר", "אֵימוֹרִין", "עַל", "חָמֵץ", "יְהֵא", "פָטוּר.", "תַּלְמוּד", "לוֹמַר", "וְכִפֵּר.", "מַה", "זְרִיקָה", "מְיוּחֶדֶת", "שֶׁהִיא", "מְעַכֶּבֶת", "אֶת", "הַכַּפָּרָה.", "אַף", "אֲנִי", "אַרְבֶּה", "הַמְקַבֵּל", "וְהַמְהַלֵּךְ", "שֶׁהֵן", "מְעַכְּבִין", "אֶת", "הָכַּפָּרָה.", "אָמַר", "לֵיהּ.", "דָּבָר", "שָׁוֶה", "בִשְׁנֵיהֶן", "מְלַמֵּד.", "דָּבָר", "שֶׁאֵינוֹ", "שָׁוֶה", "בִשְׁנֵיהֶן", "אֵינוֹ", "מְלַמֵּד.", "זֶבַח.", "מַה", "זְבִיחָה", "מְיוּחֶדֶת", "שֶׁהִיא", "מְעַכֶּבֶת", "אֶת", "הַכַּפָּרָה", "וְחַיָיבִין", "עָלֶיהָ", "בַחוּץ.", "יָצָא", "הַמְקַבֵּל", "וְהַמְהַלֵּךְ", "עַל", "חָמֵץ", "שֶׁאֵין", "חַיָיבִין", "עָלֶיהֶן", "בַּחוּץ.", "יָצְאוּ", "הֶקְטֵר", "אֵימוֹרִין", "שֶׁאֵינָן", "מְעַכְּבוֹת", "אֶת", "הָכַּפָּרָה."]

abbrev bothTests (outside indispensable : Bool) := outside && indispensable
abbrev eitherTest (outside indispensable : Bool) := outside || indispensable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-zavdi» then decide ((words.drop 50).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 57).take 1 = ["יוֹסֵה."]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 50).take 8 = ["רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹסֵה."] ∧
     (words.drop 117).take 4 = ["דָּבָר", "שָׁוֶה", "בִשְׁנֵיהֶן", "מְלַמֵּד."]) ∧
    (bothTests a b ≠ eitherTest a b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 138).take 9 = ["יָצָא", "הַמְקַבֵּל", "וְהַמְהַלֵּךְ", "עַל", "חָמֵץ", "שֶׁאֵין", "חַיָיבִין", "עָלֶיהֶן", "בַּחוּץ."] ∧
     (words.drop 147).take 7 = ["יָצְאוּ", "הֶקְטֵר", "אֵימוֹרִין", "שֶׁאֵינָן", "מְעַכְּבוֹת", "אֶת", "הָכַּפָּרָה."]) ∧
    (bothTests false true = false ∧ bothTests true false = false ∧ eitherTest false true = true ∧ eitherTest true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZavdiJointCriterion
