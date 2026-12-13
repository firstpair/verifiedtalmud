import VerifiedTalmud.Catalog
/-! 8:1:5. Model the proposed explanations as alternatives, without settling them. With a later festival and no children, the observation leaves a choice between extending the first occasion and recognizing the widow’s case. Allowing preference for her children as an independent explanation makes every assignment of the two contested rulings compatible with the later visit. Without that explanation the joint negative is excluded. -/
namespace Talmud.AFirstFestivalAndTheWidowsChildren
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "בְּרֶגֶל", "רְדוּפִין", "שָׁנוּ.", "אֵי", "זֶהוּ", "רֶגֶל", "רְדוּפִין.", "אָמַר", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן.", "זֶה", "רֶגֶל", "רִאשׁוֹן", "שֶׁאָבִיהָ", "רוֹדְפָהּ", "לְבֵית", "בַּעֲלָהּ.", "לֹא", "הָלְכָה", "רֶגֶל", "הָרִאשׁוֹן.", "רֶגֶל", "הַשֵּׁינִי", "מָהוּ", "שֶׁיֵּיעָשֶׂה", "רֶגֶל", "רְדוּפִין.", "לְעוֹלָם", "יֵשׁ", "לָהּ", "רֶגֶל", "רְדוּפִין.", "אַלְמָנָה", "מָהוּ", "שֶׁיְּהֵא", "לָהּ", "רֶגֶל", "רְדוּפִין.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "הָלְכָה", "רֶגֶל", "הָרִאשׁוֹן", "לַעֲשׂוֹת", "בְּבֵית", "אָבִיהָ.", "אוֹ", "הָדָא", "אָמְרָה.", "לְעוֹלָם", "יֵשׁ", "לָהּ", "רֶגֶל", "רְדוּפִין.", "אוֹ", "הָדָא", "אָמְרָה.", "אַלְמָנָה", "יֵשׁ", "לָהּ", "רֶגֶל", "רְדוּפִין.", "אָמַר", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן.", "תִּיפְתָּר", "שֶׁיֵּשׁ", "לָהּ", "בָּנִים", "וְאֵין", "לָהּ", "בַּעַל.", "וּסְתָם", "הָאִשָּׁה", "מַמְחָה", "לוֹמַר.", "אֶצֶל", "בָּנַיי", "אֲנִי", "רוֹצָה."]

def fits (first delayed widow children : Bool) := first || delayed || widow || children

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 11).take 4 = ["רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (d w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 22).take 10 = ["לֹא", "הָלְכָה", "רֶגֶל", "הָרִאשׁוֹן.", "רֶגֶל", "הַשֵּׁינִי", "מָהוּ", "שֶׁיֵּיעָשֶׂה", "רֶגֶל", "רְדוּפִין."] ∧
     (words.drop 60).take 8 = ["אוֹ", "הָדָא", "אָמְרָה.", "אַלְמָנָה", "יֵשׁ", "לָהּ", "רֶגֶל", "רְדוּפִין."]) ∧
    (fits false d w false = true ↔ d = true ∨ w = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 73).take 7 = ["תִּיפְתָּר", "שֶׁיֵּשׁ", "לָהּ", "בָּנִים", "וְאֵין", "לָהּ", "בַּעַל."] ∧
     (words.drop 84).take 4 = ["אֶצֶל", "בָּנַיי", "אֲנִי", "רוֹצָה."]) ∧
    ((∀ d w, fits false d w c = true) ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    simpa [fits] using h false false
  · rintro rfl d w
    simp [fits]

end Talmud.AFirstFestivalAndTheWidowsChildren
