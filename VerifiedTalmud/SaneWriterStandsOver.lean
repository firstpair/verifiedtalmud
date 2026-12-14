import VerifiedTalmud.Catalog
/-! 1:1:4. The first flag says the writer is sane, the second that a sane person stands over him. Rav Huna requires supervision for the incompetent writer. Rebbi Yose, who questioned before Samuel, is not named: this early Rebbi Yose is not the colleague of Rebbi Jonah covered by the project’s convention. Only an incompetent writer with nobody competent over him. -/
namespace Talmud.SaneWriterStandsOver
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "קַשִׁיָיתָהּ", "קוֹמֵי", "שְׁמוּאֵל", "הֲרֵי", "גִיטִּין", "הֲרֵי", "אֵין", "כָּתוּב", "בָּהֶן", "מַחֲשָׁבָה.", "וְאֵין", "מַעֲשֶׂה", "שֶׁלּוֹ", "מוֹכִיחַ", "עַל", "מַחֲשַׁבְתּוֹ.", "דְּתַנִּינָן", "הַכֹּל", "כְּשֵׁירִין", "לִכְתּוֹב", "אֶת", "הַגֶּט", "אֲפִילוּ", "שׁוֹטֶה", "חֵרֵשׁ", "וְקָטָן.", "אָמַר", "רַב", "הוּנָא", "וְהוּא", "שֶׁיְּהֵא", "פִּיקֵּחַ", "עוֹמֵד", "עַל", "גַּבָּיו.", "רִבִּי", "יוֹחָנָן", "בָּעֵי", "וְהַיְינוֹ", "וְכָתַב", "לָהּ", "לִשְמָהּ.", "חָזַר", "רִבִּי", "יוֹסֵי", "וְאָמַר", "תַּמָּן", "זֶה", "כוֹתֵב", "וְזֶה", "מְגָרֵשׁ.", "בְּרַם", "הָכָא", "הוּא", "חוֹשֵׁב", "וְהוּא", "תוֹרֵם.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "אָמַר", "הָא", "אִילּוּ", "כָּתַב", "הוּא", "וְגִירֵשׁ", "הוּא", "גֶּט", "הוּא.", "בְּרַם", "הָכָא", "הוּא", "חוֹשֵׁב", "וְהוּא", "תוֹרֵם."]

abbrev validWriter (sane supervised : Bool) : Bool := sane || supervised

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["שְׁמוּאֵל"]) else
  if p = «rav-huna» then decide ((words.drop 30).take 2 = ["רַב", "הוּנָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 60).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 29).take 9 = ["אָמַר", "רַב", "הוּנָא", "וְהוּא", "שֶׁיְּהֵא", "פִּיקֵּחַ", "עוֹמֵד", "עַל", "גַּבָּיו."]) ∧
    (validWriter false true = true ∧ validWriter false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 20).take 5 = ["הַכֹּל", "כְּשֵׁירִין", "לִכְתּוֹב", "אֶת", "הַגֶּט"]) ∧
    (validWriter a b = false ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SaneWriterStandsOver
