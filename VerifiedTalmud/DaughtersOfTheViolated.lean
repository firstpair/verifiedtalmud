import VerifiedTalmud.Catalog
/-! 3:5:4. The first flag marks a violated woman and the second the view of Rabbi Yosei son of Rabbi Yehuda, who gives her a marriage contract. Rabbi Elazar, who asks, is taken as ben Pedat. Sums are in zuz. The maneh is one hundred and a virgin’s contract is two hundred. -/
namespace Talmud.DaughtersOfTheViolated
open Catalog

def words : List String := ["רִבִּי", "אֶלְעָזָר", "שָׁאַל.", "בְּנוֹת", "אֲנוּסָה", "מַהוּ", "שֶׁיְּהֵא", "לָהֶן", "בְּתְנַאי", "כְתוּבָּתָהּ.", "פְּשִׁיטָא", "לִי", "בָאֲנוּסָה", "דְּלֵית", "לָהּ", "בְּנִין", "דִּיכְרִין.", "כִּמְּפוּתָּה", "דְּלֵית", "לָהּ", "בְּנָן", "נוּקְבָן.", "אִין", "תֵּימַר", "תְּרֵיהוֹן", "צְרִיכָה", "לֵהּ.", "נִשְׁאוֹל.", "בְּנוֹת", "אֲנוּסָה", "וּבְנוֹת", "מְפוּתָּה", "מַהוּ", "שֶׁיֵּשׁ", "לָהֶן", "בְּתְנַאי", "כְתוּבָּה.", "הֵן", "דִּצְרִיכָה", "לִי", "כְרַבָּנִין.", "הֵן", "דִפְשִׁיטָא", "לֵיהּ", "כְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה.", "דְּתַנֵּי.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה", "אוֹמֵר.", "הָאוֹנֵס", "נוֹתֵן", "כְּתוּבַּת", "מְנָה."]

abbrev hasTerms (violated yoseView : Bool) := !violated || yoseView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 3 = ["רִבִּי", "אֶלְעָזָר", "שָׁאַל."]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 49).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה", "אוֹמֵר."]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 28).take 8 = ["בְּנוֹת", "אֲנוּסָה", "וּבְנוֹת", "מְפוּתָּה", "מַהוּ", "שֶׁיֵּשׁ", "לָהֶן", "בְּתְנַאי"]) ∧
    (hasTerms true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (violated virgin : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 54).take 3 = ["הָאוֹנֵס", "נוֹתֵן", "כְּתוּבַּת"]) ∧
    (violated = 100 → virgin = 200 → 2*violated = virgin) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DaughtersOfTheViolated
