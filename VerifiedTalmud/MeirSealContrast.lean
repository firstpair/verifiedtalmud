import VerifiedTalmud.Catalog
/-! 1:6:3. Restrict to the listed operations. The loosen flag distinguishes loosening from the three other acts. Consider only the permissions for vessel seals and seals attached to the ground. -/
namespace Talmud.MeirSealContrast
open Catalog

def words : List String := ["כָּל", "אֵילּוּ", "בְּיוֹם", "טוֹב", "אֵין", "צוֹרֶךְ", "לוֹמַר", "בַּשַּׁבָּת.", "אִילֵּין", "אִינִּין.", "וְהָא", "אִית", "לָךְ", "חוֹרַנִין.", "סְקִילָה", "בַשַּׁבָּת.", "אֵין", "סְקִילָה", "בַיּוֹם", "טוֹב.", "כָּרֵת", "בַּשַּׁבָּת.", "אֵין", "כָּרֵת", "בַּיּוֹם", "טוֹב.", "מַכּוֹת", "בַּיּוֹם", "טוֹב.", "אֵין", "מַכּוֹת", "בַּשַּׁבָּת.", "אִין", "תֵּימַר.", "בִּדְבָרִים", "שֶׁיֵּשׁ", "בָּהֶן", "אוֹכל", "נֶפֶשׁ", "אֲתִינָן", "מִיתְנֵי.", "וְהָא", "תַנִּינָן.", "מַשְׁחִילִין", "פֵּירוֹת", "דֶּרֶךְ", "אֲרוּבָּה", "בְּיוֹם", "טוֹב", "אֲבָל", "לֹא", "בַשַּׁבָּת.", "וְעוֹד", "מִן", "הָדָא.", "שׁוֹחֲקִין", "עֲצֵי", "בְשָׂמִים", "לַמִּילָה", "בַיּוֹם", "טוֹב", "אֲבָל", "לֹא", "בַשַּׁבָּת.", "אָמַר", "רִבִּי", "יוֹסֵה.", "וְהוּא", "שֶׁמָּל.", "וְעוֹד", "מִן", "הָדָא", "דְּתַנֵּי.", "מוֹדִין", "חֲכָמִין", "לְרִבִּי", "מֵאִיר", "בְּחוֹתָמוֹת", "שֶׁבַּקַּרְקַע", "שֶׁמְפַקְפְּקִין", "וּמַפְקִיעִין", "וּמַתִּירִין", "וְחוֹתְכִין.", "בַּשַּׁבָּת", "מְפַקְפְּקִין", "אֲבָל", "לֹא", "מַפְקִיעִין", "וְלֹא", "מַתִּירִין", "וְלֹא", "חוֹתְכִין.", "וּבַכֵּלִים", "בַּשַּׁבָּת", "מוּתָּר.", "אֵין", "צוֹרֶךְ", "לוֹמַר", "בְּיוֹם", "טוֹב."]

abbrev allowed (sabbath ground loosen : Bool) := sabbath = false ∨ ground = false ∨ loosen = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 76).take 1 = ["מֵאִיר"]) else
  false

theorem textualCase (ground loosen : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 73).take 6 = ["מוֹדִין", "חֲכָמִין", "לְרִבִּי", "מֵאִיר", "בְּחוֹתָמוֹת", "שֶׁבַּקַּרְקַע"] ∧
     (words.drop 83).take 5 = ["בַּשַּׁבָּת", "מְפַקְפְּקִין", "אֲבָל", "לֹא", "מַפְקִיעִין"]) ∧
    ((allowed false ground loosen ∧ ¬ allowed true ground loosen) ↔ ground = true ∧ loosen = false) := by
  refine ⟨by decide, ?_⟩
  cases ground <;> cases loosen <;> decide

theorem consequence (loose : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 92).take 3 = ["וּבַכֵּלִים", "בַּשַּׁבָּת", "מוּתָּר."] ∧
     (words.drop 95).take 5 = ["אֵין", "צוֹרֶךְ", "לוֹמַר", "בְּיוֹם", "טוֹב."]) ∧
    ((∀ s g : Bool, allowed s g loose) ↔ loose = true) := by
  refine ⟨by decide, ?_⟩
  cases loose <;> decide

end Talmud.MeirSealContrast
