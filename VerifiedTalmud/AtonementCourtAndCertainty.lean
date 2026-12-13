import VerifiedTalmud.Catalog
/-! 1:1:4. Among the stated personal obligations, compare definite guilt with a suspended guilt offering. Assume the original obligation is outstanding. Combine the court-reliance exclusion with the distinction between definite and suspended offerings. Only an initially liable individual with a suspended offering changes status. -/
namespace Talmud.AtonementCourtAndCertainty
open Catalog

def words : List String := ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יִשְׁמָעֵאל", "דְּלָא", "מַפְנֶה", "אָהֵן", "קִרְיָיה", "בִּמְחוּיָיבֵי", "חַטָּאוֹת", "וַאֲשָׁמוֹת", "וַודָּאִין", "שֶׁעָבַר", "עֲלֵיהֶן", "יוֹם", "הַכִּיפּוּרִים", "נִיחָא.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "עֲקִיבָה", "דְּמַפְנֶה", "אָהֵן", "קִרְיָיה", "בִּמְחוּיָיבֵי", "חַטָּאוֹת", "וַאֲשָׁמוֹת", "וַודָּאִין", "שֶׁעָבַר", "עֲלֵיהֶן", "יוֹם", "הַכִּיפּוּרִים.", "דְּתַנֵּי.", "מְנַיִין", "לִמְחוּיָיבֵי", "חַטָּאוֹת", "וַאֲשָׁמוֹת", "וַודָּאִין", "שֶׁעָבַר", "עֲלֵיהֶן", "יוֹם", "הַכִּיפּוּרִים", "שֶׁהֵן", "חַיָיבִין", "לְהָבִיא", "לְאַחַר", "יוֹם", "הַכִּיפּוּרִים", "וְחַיְיבֵי", "אֲשָׁמוֹת", "תְּלוּיִין", "פְּטוּרִין.", "תַּלְמוּד", "לוֹמַר", "אוֹ", "הוֹדַע", "אֵלָיו", "חַטָּאתוֹ", "וְהֵבִיא.", "אַף", "לְאַחַר", "יוֹם", "הַכִּיפּוּרִים.", "מִן", "הָדָא.", "נֶפֶשׁ", "כִּי", "תֶחֱטָא.", "אַחַת", "תֶּחֱטָא.", "בַּעֲשׂוֹתָהּ.", "הֲרֵי", "אֵילּוּ", "מִיעוּטִין.", "הַתּוֹלֶה", "בְעַצְמוֹ", "חַיָיב.", "הַתּוֹלֶה", "בְבֵית", "דִּין", "פָּטוּר."]

def remaining (personal certain passed : Bool) := personal && (certain || !passed)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["דְּרִבִּי", "יִשְׁמָעֵאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 19).take 2 = ["דְּרִבִּי", "עֲקִיבָה"]) else
  false

theorem textualCase (certain : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 43).take 5 = ["חַיָיבִין", "לְהָבִיא", "לְאַחַר", "יוֹם", "הַכִּיפּוּרִים"] ∧
     (words.drop 48).take 4 = ["וְחַיְיבֵי", "אֲשָׁמוֹת", "תְּלוּיִין", "פְּטוּרִין."]) ∧
    (remaining true certain true = true ↔ certain = true) := by
  refine ⟨by decide, ?_⟩
  cases certain <;> decide

theorem consequence (personal certain : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 74).take 3 = ["הַתּוֹלֶה", "בְעַצְמוֹ", "חַיָיב."] ∧
     (words.drop 77).take 4 = ["הַתּוֹלֶה", "בְבֵית", "דִּין", "פָּטוּר."]) ∧
    (remaining personal certain false ≠ remaining personal certain true ↔ personal = true ∧ certain = false) := by
  refine ⟨by decide, ?_⟩
  cases personal <;> cases certain <;> decide

end Talmud.AtonementCourtAndCertainty
