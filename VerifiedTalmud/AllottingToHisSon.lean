import VerifiedTalmud.Catalog
/-! 1:2:20. The first flag selects Rebbi Simeon ben Laqish’s view, the second says the son is an adult, the third that he agrees. For Rebbi Joḥanan any son, with or without consent. Rebbi Samuel bar Avduma is taken to be the catalog’s Rebbi Samuel bar Eudaimon (spelled אבדומי there). Only an adult son who agrees. -/
namespace Talmud.AllottingToHisSon
open Catalog

def words : List String := ["וְאִם", "לִבְנוֹ", "יִיעָדֶנָּה.", "לְדַעַת.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "לֵית", "כָּאן", "לְדַעַת.", "אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא.", "אִית", "כָּאן", "כְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "אֶבְדוֹמָא.", "אֲפִילוּ", "תֵימָא", "אִית", "כָּאן", "כְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה.", "וְלֹא", "קָטָן", "הוּא.", "וְאִם", "לִבְנוֹ", "יִיעָדֶנָּה.", "לְדַעַת.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "מְיָיעֲדָהּ", "בֵּין", "לִבְנוֹ", "גָדוֹל", "בֵּין", "לִבְנוֹ", "קָטָן", "בֵּין", "לְדַעַת", "בֵּין", "שֶׁלֹּא", "לְדַעַת.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "אֵינוֹ", "מְיָיעֲדָהּ", "אֶלָּא", "לִבְנוֹ", "גָדוֹל.", "וּבִלְבַד", "לְדַעַת."]

abbrev mayAllot (reshLakish adultSon withConsent : Bool) : Bool := !reshLakish || (adultSon && withConsent)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 41).take 3 = ["רִבִּי", "יוֹחָנָן", "אָמַר."]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 11).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא."]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 17).take 4 = ["כְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יְהוּדָה."]) else
  if p = «rebbi-samuel-b-eudaimon» then decide ((words.drop 22).take 4 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "אֶבְדוֹמָא."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 56).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rebbi-samuel-b-eudaimon» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 44).take 7 = ["מְיָיעֲדָהּ", "בֵּין", "לִבְנוֹ", "גָדוֹל", "בֵּין", "לִבְנוֹ", "קָטָן"]) ∧
    (mayAllot false false false = true ∧ mayAllot false true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rebbi-samuel-b-eudaimon» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 61).take 5 = ["אֵינוֹ", "מְיָיעֲדָהּ", "אֶלָּא", "לִבְנוֹ", "גָדוֹל."]) ∧
    (mayAllot true a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AllottingToHisSon
