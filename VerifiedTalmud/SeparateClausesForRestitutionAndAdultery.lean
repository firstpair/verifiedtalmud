import VerifiedTalmud.Catalog
/-! 7:2:2. For the eligible marriage in Meir’s account in paragraph 1, track the principal and the separate adultery clause. Record which textual conditions are met, without modeling a judicial decision. Hold the adultery condition fixed. Only the first clause in this comparison varies with eating. -/
namespace Talmud.SeparateClausesForRestitutionAndAdultery
open Catalog

def words : List String := ["הלכה:", "כָּךְ", "הִיא", "מַתְנִיתָא", "זִינְתָה", "מִיתָתָהּ", "בִּשְׂרֵיפָה."]

def context7s2p1 : List String := ["משנה:", "בַּת", "כֹּהֵן", "שֶׁנִּישְׂאֵת", "לְיִשְׂרָאֵל", "וְאַחַר", "כָּךְ", "אָכְלָה", "תְרוּמָה", "מְשַׁלֶּמֶת", "אֶת", "הַקֶּרֶן", "וְאֵינָהּ", "מְשַׁלֶּמֵת", "אֶת", "הַחוֹמֶשׁ.", "וּמִיתָתָהּ", "בִּשְׂרֵיפָה.", "נִישְׂאֵת", "לְאֶחָד", "מִכָּל", "הַפְְּסוּלִין", "מְשַׁלֶּמֶת", "קֶרֶן", "וְחוֹמֶשׁ", "וּמִיתָתָהּ", "בְּחֵנֶק", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "וַחֲכָמִים", "אוֹמְרִים", "זוֹ", "וְזוֹ", "מְשַׁלְּמוֹת", "אֶת", "הַקֶּרֶן", "וְאֵין", "מְשַׁלְּמוֹת", "אֶת", "הַחוֹמֶשׁ.", "וּמִיתָתָן", "בִּשְׂרֵיפָה.", "הַמַּאֲכִיל", "אֶת", "בָּנָיו", "קְטַנִּים", "וְאֶת", "עֲבָדָיו", "בֵּין", "גְּדוֹלִים", "בֵּין", "קְטַנִּים", "הָאוֹכֵל", "תְּרוּמַת", "חוּצָה", "לָאָרֶץ", "וְהָאוֹכֵל", "פָּחוֹת", "מִכְּזַיִת", "תְּרוּמָה", "מְשַׁלֵּם", "אֶת", "הַקֶּרֶן", "וְאֵינוֹ", "מְשַׁלֵּם", "אֶת", "הַחוֹמֶשׁ", "וְהַתַשְׁלוּמִין", "חוּלִין.", "אִם", "רָצָה", "הַכֹּהֶן", "לִמְחוֹל", "לוֹ", "מוֹחֵל.", "זֶה", "הַכְּלָל", "כָּל", "הַמְּשַׁלֵּם", "קֶרֶן", "וְחוֹמֶשׁ", "וְתַשְׁלוּמִין", "תְּרוּמָה", "אִם", "רָצָה", "הַכֹּהֵן", "לִמְחוֹל", "אֵינוֹ", "מוֹחֵל", "וְכָל", "הַמְּשַׁלֵּם", "אֶת", "הַקֶּרֶן", "וְאֵינוֹ", "מְשַׁלֵּם", "אֵֶת", "הַחוֹמֶשׁ", "וְהַתַשְׁלוּמִין", "חוּלִין", "אִם", "רָצָה", "הַכֹּהֵן", "לִמְחוֹל", "מוֹחֵל."]
abbrev clauses1836 (ate adultery : Bool) := (ate, adultery)
abbrev conflated1836 (ate : Bool) := (ate, ate)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context7s2p1.drop 28).take 2 = ["רִבִּי", "מֵאִיר."]) else
  false

theorem textualCase (e a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 6 = ["כָּךְ", "הִיא", "מַתְנִיתָא", "זִינְתָה", "מִיתָתָהּ", "בִּשְׂרֵיפָה."]) ∧
    (clauses1836 e a ≠ conflated1836 e ↔ e ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

theorem consequence (e f a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 3 = ["זִינְתָה", "מִיתָתָהּ", "בִּשְׂרֵיפָה."]) ∧
    ((clauses1836 e a).2 = (clauses1836 f a).2 ∧ ((clauses1836 e a).1 = (clauses1836 f a).1 ↔ e = f)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases f <;> cases a <;> decide

end Talmud.SeparateClausesForRestitutionAndAdultery
