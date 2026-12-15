import VerifiedTalmud.Catalog
/-! 1:1:7. Rebbi Abba bar Mamal objected from a baraita; Rebbi Yose (רבי יוסה, the JT Amora entered as rabbi-yose-b-zevida by convention) completes it: no divorce unless they hear his voice. Flags: voice heard, head nodded. The last reply (Rebbi Mana, left unnamed as an identical-entry case) says nodding the head has the status of hearing the voice; any teacher other than Rebbi Yose reads it so here. -/
namespace Talmud.NodOfTheHeadInsteadOfTheVoice
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "חֲלוּקִין", "עַל", "הַשּׁוֹנֶה", "הַזֶּה.", "אָמְרִין", "וְהָא", "מַתְנִיתָן", "פְלִיגָא", "נִתְחָרֵשׁ", "הוּא", "אוֹ", "נִשָּׁטֶה", "אֵינוֹ", "מוֹצִיא", "עוֹלָמִית.", "וְיִכְתּוֹב", "וִיקַיְימוּ", "אֲחֵרִים", "כְּתַב", "יָדָיו.", "קַיְימוּנָהּ", "בִּשְׁאֵינוֹ", "יוֹדֵעַ", "לִכְתּוֹב.", "מוֹתִיב", "רִבִּי", "בָּא", "בַּר", "מָמָל", "וְהָא", "מַתְנִיתָא", "פְלִיגָא", "וַהֲרֵי", "שֶׁכָּתַב", "כְּתַב", "יָדָיו", "אוֹ", "שֶׁאָמַר", "לַסּוֹפֵר", "כְּתוֹב", "וְלָעֵדִים", "חֲתוֹמוּ", "אַף", "עַל", "פִּי", "שֶׁכָּתְבוּ", "וְחָתְמוּ", "וְנָתְנוּ", "לוֹ", "וְחָזַר", "וּנְתָנוֹ", "לָהּ", "אֵינוֹ", "גֶט.", "אָמַר", "רִבִּי", "יוֹסָה", "אֱמֹר", "סוֹפָה", "וְלֵית", "הִיא", "פְלִיגָא", "אֵינוֹ", "גֶט", "עַד", "שֶׁיִּשְׁמְעוּ", "אֶת", "קוֹלוֹ.", "שֶׁאָמַר", "לַסּוֹפֵר", "כְּתוֹב", "וְלָעֵדִים", "חֲתוֹמוּ", "לֹא", "סוֹף", "דָּבָר", "עַד", "שֶׁיִּשְׁמְעוּ", "אֶת", "קוֹלוֹ.", "אֶלָּא", "אֲפִילוּ", "הִרְכִין", "בְּרֹאשׁוֹ", "אַתְּ", "אָמַר", "לֵית", "כָּאן", "וְאַף", "הָכָא", "לֵית", "כָּאן.", "אָמַר", "רִבִּי", "מָנָא", "אִית", "כָּאן", "הִיא", "שְׁמִיעַת", "הַקּוֹל", "הִיא", "הַרְכָנַת", "רֹאשׁ."]

abbrev getValid (p : Person) (voiceHeard nodded : Bool) : Bool := if p = «rabbi-yose-b-zevida» then voiceHeard else voiceHeard || nodded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 64).take 2 = ["רִבִּי", "יוֹסָה"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 34).take 4 = ["רִבִּי", "בָּא", "בַּר", "מָמָל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 71).take 5 = ["אֵינוֹ", "גֶט", "עַד", "שֶׁיִּשְׁמְעוּ", "אֶת"]) ∧
    (getValid «rabbi-yose-b-zevida» a b = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 106).take 5 = ["הִיא", "שְׁמִיעַת", "הַקּוֹל", "הִיא", "הַרְכָנַת"]) ∧
    (getValid «rebbi-abba-b-rebbi-mamal» a b = (a || b) ∧ getValid «rabbi-yose-b-zevida» false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NodOfTheHeadInsteadOfTheVoice
