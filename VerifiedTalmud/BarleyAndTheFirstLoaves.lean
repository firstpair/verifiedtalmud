import VerifiedTalmud.Catalog
/-! 2:1:9. Rabbi Yoḥanan reports Rabbi Yishmael’s analogy. Rabbi Akiva’s separate argument excludes an earlier wheat offering if the two loaves are to be first for wheat. Among wheat and barley this leaves barley. Removing the requirement of priority for the loaves changes the test exactly for the earlier wheat alternative. -/
namespace Talmud.BarleyAndTheFirstLoaves
open Catalog

def words : List String := ["רִבִּי", "יוֹחָנָן", "בְשֵׁם", "רִבִּי", "יִשְׁמָעֵאל.", "מִנְחַת", "מִנְחַת.", "מַה", "מִנְחַת", "שֶׁנֶּאֱמַר", "לְהַלָּן", "שְׂעוֹרִין", "אַף", "כָּאן", "שְׂעוֹרִין.", "אָמַר", "רִבִּי", "לִעֶזֶר.", "נֶאֱמַר", "כָּאן", "אָבִיב", "וְנֶאֱמַר", "בְּמִצְרַיִם", "אָבִיב.", "מַה", "אָבִיב", "הָאָמוּר", "בְּמִצְרָיִם", "שְׂעוֹרִין", "אַף", "כָּאן", "שְׂעוֹרִין.", "רִבִּי", "עֲקִיבָה", "אוֹמֵר.", "נֶאֱמַר", "לַצִּיבּוּר.", "הֲבֵא", "בִיכּוּרִים", "בַּפֶּסַח", "וַהֲבֵא", "בִיכּוּרִים", "בָּעֲצֶרֶת.", "אִם", "מָצִינוּ", "שֶׁמִּמִּין", "שֶׁהַיָּחִיד", "מֵבִיא", "חוֹבָתוֹ", "מִמֶּנּוּ", "הַצִּיבּוּר", "מֵבִיא", "בִּיכּוּרִים", "בָּעֲצֶרֶת.", "מֵאֵי", "זֶה", "מִין", "הַיָּחִיד", "מֵבִיא", "חוֹבָתוֹ.", "מִן", "הַשְּׂעוֹרִין.", "אַף", "הַצִּיבּוּר", "לֹא", "יָבִיא", "אֶלָּא", "מִן", "הַשְּׂעוֹרִין.", "אִם", "תֹּאמַר.", "מִן", "הַחִיטִּין.", "אֵין", "שְׁתֵּי", "הַלֶּחֶם", "בִּיכּוּרִין."]

def compatible (earlierWheat loavesFirst : Bool) := !(earlierWheat && loavesFirst)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 32).take 2 = ["רִבִּי", "עֲקִיבָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 3).take 2 = ["רִבִּי", "יִשְׁמָעֵאל."]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 8 = ["מַה", "מִנְחַת", "שֶׁנֶּאֱמַר", "לְהַלָּן", "שְׂעוֹרִין", "אַף", "כָּאן", "שְׂעוֹרִין."] ∧
     (words.drop 69).take 8 = ["אִם", "תֹּאמַר.", "מִן", "הַחִיטִּין.", "אֵין", "שְׁתֵּי", "הַלֶּחֶם", "בִּיכּוּרִין."]) ∧
    (compatible w true = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 37).take 6 = ["הֲבֵא", "בִיכּוּרִים", "בַּפֶּסַח", "וַהֲבֵא", "בִיכּוּרִים", "בָּעֲצֶרֶת."] ∧
     (words.drop 73).take 4 = ["אֵין", "שְׁתֵּי", "הַלֶּחֶם", "בִּיכּוּרִין."]) ∧
    (compatible w true ≠ compatible w false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BarleyAndTheFirstLoaves
