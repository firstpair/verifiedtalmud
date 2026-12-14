import VerifiedTalmud.Catalog
/-! 4:4:1. Number the offerings: 0 purification, 1 elevation, 2 well-being. If the animal was his, none is offered: it goes out to graze with the herd. With the same numbering: the purification offering dies, the elevation and well-being offerings are offered as such. -/
namespace Talmud.NaziriteAnimalAfterAnnulment
open Catalog

def words : List String := ["משנה:", "הָאִשָּׁה", "שֶׁנָּדְרָה", "בַנָּזִיר", "הִפְרִישָׁה", "אֶת", "בְּהֶמְתָּהּ", "וְאַחַר", "כָּךְ", "הֵיפֵר", "לָהּ", "בַּעֲלָהּ", "אִם", "שֶלּוֹ", "הָיְתָה", "בְּהֵמָה", "תֵּצֵא", "וְתִרְעֶה", "בָּעֵדֶר.", "וְאִם", "מִשֶּׁלָּהּ", "הָיְתָה", "בְּהֵמָה", "הַחַטָּאת", "תָּמוּת", "וְהָעוֹלָה", "תִּיקְרַב", "עוֹלָה", "וּשְׁלָמִים", "יִקְרְבוּ", "שְׁלָמִים", "וְנֶאֱכָלִין", "לְיוֹם", "אֶחָד", "וְאֵינָן", "טְעוּנִין", "לֶחֶם.", "הָיוּ", "לָהּ", "מָעוֹת", "סְתוּמִים", "יִפְּלוּ", "לִנְדָבָה.", "מָעוֹת", "מְפוֹרָשִים", "דְּמֵי", "חַטָּאת", "יֵלְכוּ", "לְיַם", "הַמֶּלַח", "לֹא", "נֶהֱנִין", "וְלֹא", "מוֹעֲלִין.", "דְּמֵי", "עוֹלָה", "יָבִיאוּ", "עוֹלָה", "וּמוֹעֲלִין", "בָּהֶן.", "דְּמֵי", "שְׁלָמִים", "יָבִיאוּ", "שְׁלָמִים", "וְנֶאֱכָלִין", "לְיוֹם", "אֶחָד", "וְאֵינָן", "טְעוּנִין", "לֶחֶם."]

abbrev offeredAfterAnnulment (husbands : Bool) (kind : Nat) : Bool := !husbands && decide (kind ≠ 0)

theorem textualCase (k : Nat) :
    ((words.drop 12).take 7 = ["אִם", "שֶלּוֹ", "הָיְתָה", "בְּהֵמָה", "תֵּצֵא", "וְתִרְעֶה", "בָּעֵדֶר."]) ∧
    (offeredAfterAnnulment true k = false) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence  :
    ((words.drop 23).take 8 = ["הַחַטָּאת", "תָּמוּת", "וְהָעוֹלָה", "תִּיקְרַב", "עוֹלָה", "וּשְׁלָמִים", "יִקְרְבוּ", "שְׁלָמִים"]) ∧
    (offeredAfterAnnulment false 0 = false ∧ offeredAfterAnnulment false 1 = true ∧ offeredAfterAnnulment false 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NaziriteAnimalAfterAnnulment
