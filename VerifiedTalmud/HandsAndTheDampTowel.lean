import VerifiedTalmud.Catalog
/-! 8:3:3. For the damp towel on the cushion, fix the alleged chain of transfer to hands. One reply dismisses doubtful transfer, another removes the hands issue for ordinary food. Either suffices in the stated overlap. Vary the uncertainty and the ordinary-food setting independently. A positive value records an objection left unanswered by that reason alone. -/
namespace Talmud.HandsAndTheDampTowel
open Catalog

def words : List String := ["וּמַה", "טַעַמוֹן", "דְּבֵית", "הִלֵּל", "לְעוֹלָם", "סָפֵק", "מַשְׁקִין", "לְיָדַיִם", "טָהוֹר.", "דָּבָר", "אַחֵר", "אֵין", "יְָדַיִם", "לְחוּלִּין."]

def context8s3p1 : List String := ["משנה:", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "מְקַנֵּחַ", "יָדָיו", "בְּמַפָּה", "וּמֵנִיחָהּ", "עַל", "הַשּׁוּלְחָן.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "עַל", "הַכֶּסֶת."]
def context8s3p2 : List String := ["הלכה:", "מַתְנִיתָא", "בְּשׁוּלְחָן", "שֶׁל", "שַׁיִשׁ", "וְשֶׁל", "פְּרָקִים", "שֶׁאֵינוֹ", "מְקַבֵּל", "טוּמְאָה.", "מַה", "טַעַמוֹן", "דְּבֵית", "שַׁמַּאי", "שֶׁלֹּא", "יִטָּמֵאוּ", "מַשְׁקִין", "שֶׁבְּמַפָּה", "מִן", "הַכֶּסֶת", "וְיַחְזְרוּ", "וִיטַמְּאוּ", "אֶת", "יָדָיו."]
def concern (doubt ordinary byDoubt : Bool) := if byDoubt then !doubt else !ordinary

theorem textualCase (explanation : Bool) :
    ((words.drop 0).take 9 = ["וּמַה", "טַעַמוֹן", "דְּבֵית", "הִלֵּל", "לְעוֹלָם", "סָפֵק", "מַשְׁקִין", "לְיָדַיִם", "טָהוֹר."]) ∧
    (((context8s3p1.drop 10).take 5 = ["וּבֵית", "הִלֵּל", "אוֹמְרִים", "עַל", "הַכֶּסֶת."] ∧ (context8s3p2.drop 14).take 10 = ["שֶׁלֹּא", "יִטָּמֵאוּ", "מַשְׁקִין", "שֶׁבְּמַפָּה", "מִן", "הַכֶּסֶת", "וְיַחְזְרוּ", "וִיטַמְּאוּ", "אֶת", "יָדָיו."]) ∧ (concern true true explanation = false ∧ concern false false explanation = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases explanation <;> decide

theorem consequence (uncertain ordinary : Bool) :
    ((words.drop 9).take 5 = ["דָּבָר", "אַחֵר", "אֵין", "יְָדַיִם", "לְחוּלִּין."]) ∧
    (((context8s3p1.drop 10).take 5 = ["וּבֵית", "הִלֵּל", "אוֹמְרִים", "עַל", "הַכֶּסֶת."] ∧ (context8s3p2.drop 14).take 10 = ["שֶׁלֹּא", "יִטָּמֵאוּ", "מַשְׁקִין", "שֶׁבְּמַפָּה", "מִן", "הַכֶּסֶת", "וְיַחְזְרוּ", "וִיטַמְּאוּ", "אֶת", "יָדָיו."]) ∧ (concern uncertain ordinary true ≠ concern uncertain ordinary false ↔ uncertain ≠ ordinary)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases uncertain <;> cases ordinary <;> decide

end Talmud.HandsAndTheDampTowel
