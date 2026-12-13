import VerifiedTalmud.Catalog
/-! 6:6:7. Compare the human boundary suggested for the bird with the geographic boundary specified for the other offerings. Model just the boundary condition and hold other prerequisites fixed. When the location remains fixed, changing whether the case involves a human affects only the proposed human boundary. The comparison does not itself decide the impurity question. -/
namespace Talmud.ManaAndTheLocationOfTheBoundary
open Catalog

def words : List String := ["רִבִּי", "לָעְזָר", "שָׁאַל.", "פָּרִים", "הַנִּשְׂרָפִין", "וּשְׂעִירִים", "הַנִּשְׂרָפִין", "מָהוּ", "שֶׁיְּטַמּוּ", "בְגָדִים", "בְּלֹא", "הֶכְשֵׁר", "בְלֹא", "טוֹמְאָה", "מִפְּנֵי", "שֶׁסּוֹפָן", "לִטַּמּוֹת", "טוּמְאָה", "חֲמוּרָה.", "הָתִיב", "שְׁמוּאֵל", "קַפּוֹדָקִיָּא.", "מֵעַתָּה", "יְטַמּוּ", "אֶת", "אֵימוֹרֵיהֶן.", "אֶלָּא", "בְּשֶׁפִּירְשׁוּ.", "וַאֲפִילוּ", "תֵימַר.", "לֹא", "פִירְשׁוּ.", "כְּהָדָא.", "אֵין", "מֵי", "חַטָּאת", "מְטַמִּין", "דָּבָר", "לַחְזֹר", "וְלִיטַּמּוֹת", "מִמֶּנּוּ.", "הָתִיב", "רִבִּי", "יִרְמְיָה.", "הֲרֵי", "נִבְלַת", "עוֹף", "הַטָּהוֹר", "הֲרֵי", "הוּא", "מְטַמֵּא", "טוּמְאַת", "אוֹכְלִין", "בְּלֹא", "הֶכְשֵׁר", "בְלֹא", "טוֹמְאָה", "מִפְּנֵי", "שֶׁסּוֹפָן", "לְיטַּמּוֹת", "טוּמְאָה", "חֲמוּרָה.", "אָמַר", "רִבִּי", "יוֹסֵה.", "נִבְלַת", "עוֹף", "הַטָּהוֹר", "אֵין", "לָהּ", "מְחִיצָה.", "אֵילּוּ", "יֵשׁ", "לָהֶן", "מְחִיצָה.", "אָמַר", "רִבִּי", "מָנָא.", "נִבְלַת", "הָעוֹף", "הַטָּהוֹר", "יֵשׁ", "לָהּ", "מְחִיצָה.", "אָדָם", "הוּא", "מְחִיצָתָהּ.", "דְּאִי", "לֹא", "כֵן", "אִילּוּ", "הֵבִיא", "כֶלֶב", "וְהִלְבִּישׁוֹ", "בְגָדִים", "וְהֶאֱכִילוֹ", "נִבְלַת", "עוֹף", "הַטָּהוֹר.", "שֶׁמָּא", "אֵינוֹ", "מְטַמֵּא", "בְגָדִים", "בְּבֵית", "הַבְּלִיעָה.", "אָמַר", "רִבִּי", "לָעְזָר", "דְּרוֹמִיָּא.", "נִבְלַת", "הָעוֹף", "הַטָּהוֹר", "מְחִיצָתָהּ", "בְּכָל", "מָקוֹם.", "אֵילּוּ", "מְחִיצָתָן", "חוּץ", "לִירוּשָׁלִַם."]

def meets (portable human outside : Bool) := if portable then human else outside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mana-(ii)» then decide ((words.drop 76).take 2 = ["רִבִּי", "מָנָא."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 2 = ["רִבִּי", "לָעְזָר"]) else
  false

theorem textualCase (h o : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 84).take 3 = ["אָדָם", "הוּא", "מְחִיצָתָהּ."] ∧
     (words.drop 112).take 3 = ["מְחִיצָתָהּ", "בְּכָל", "מָקוֹם."] ∧
     (words.drop 115).take 4 = ["אֵילּוּ", "מְחִיצָתָן", "חוּץ", "לִירוּשָׁלִַם."]) ∧
    (meets true h o ≠ meets false h o ↔ h ≠ o) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

theorem consequence (p o : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 90).take 3 = ["אִילּוּ", "הֵבִיא", "כֶלֶב"] ∧
     (words.drop 93).take 2 = ["וְהִלְבִּישׁוֹ", "בְגָדִים"] ∧
     (words.drop 84).take 3 = ["אָדָם", "הוּא", "מְחִיצָתָהּ."]) ∧
    (meets p true o ≠ meets p false o ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases o <;> decide

end Talmud.ManaAndTheLocationOfTheBoundary
