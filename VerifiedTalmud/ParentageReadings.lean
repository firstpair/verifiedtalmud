import VerifiedTalmud.Catalog
/-! 4:6:5. The paternal requirement of Rabbi Yehuda and the alternative of Rabbi Eliezer ben Yaakov differ exactly when the mother alone meets the criterion. The passage also records Rabbi Shimon’s different test. In the further view attributed to Rabbi Shimon, with y the day of the third birthday, the strict threshold excludes the next day. -/
namespace Talmud.ParentageReadings
open Catalog

def words : List String := ["רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב", "אוֹמֵר", "כול׳.", "תַּמָּן", "תַּנִּינָן.", "רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב", "אוֹמֵר.", "הָאִשָּׁה", "בַת", "גֵּרִים", "לֹא", "תִינָּשֵׂא", "לִכְהוּנָּה", "עַד", "שֶׁתְּהֵא", "אִמָּהּ", "מִיִּשְׂרָאֵל.", "וְכוּלְּהוּ", "מִקְרָא", "אֶחָד", "דָּרְשׁוּ.", "כִּי", "אִם", "בְּתוּלוֹת", "מִזֶּרַע", "בֵּית", "יִשְׂרָאֵל.", "רִבִּי", "יוּדָה", "אוֹמֵר", "עַד", "שֶׁיְּהֵא", "אָבִיהָ", "מִיִּשְׂרָאֵל.", "רִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב", "אוֹמֵר.", "עַד", "שֶׁיְּהֵא", "אוֹ", "אָבִיהָ", "אוֹ", "אִמָּהּ", "מִיִּשְׂרָאֵל.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "עַד", "שֶׁיִּוָולְדוּ", "בִקְדוּשַּׁת", "יִשְׂרָאֵל.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "עַד", "שֶׁיָּבוֹאוּ", "בְּתוּלִים", "בִּקְדוּשַּׁת", "יִשְׂרָאֵל.", "תַּנֵּי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן.", "גִּיּוֹרֶת", "שֶׁנִּתְגַּיְירָה", "פְּחוּתָה", "מִבַּת", "שָׁלֹשׁ", "שָׁנִים", "וְיוֹם", "אֶחָד", "כְּשֵׁירָה", "לִכְהוּנָּה.", "מַה", "טַעַם.", "וְכָל", "הַטַּף", "בַּנָּשִׁים", "אֲשֶׁר", "לֹא", "יָדְעוּ", "מִשְׁכַּב", "זָכָר", "הֶחַיּוּ", "לָכֶם.", "וּפִינְחָס", "עַמָּהֶן.", "מָה", "עַבְדִּין", "לֵיהּ", "רַבָּנִין.", "הֶחַיּוּ", "לָכֶם.", "לָעֲבָדִים", "וְלִשְׁפָחוֹת."]

def paternal (father : Bool) := father
def eitherParent (father mother : Bool) := father || mother

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 33).take 2 = ["רִבִּי", "יוּדָה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 59).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  false

theorem textualCase (f m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 33).take 7 = ["רִבִּי", "יוּדָה", "אוֹמֵר", "עַד", "שֶׁיְּהֵא", "אָבִיהָ", "מִיִּשְׂרָאֵל."] ∧
     (words.drop 45).take 7 = ["עַד", "שֶׁיְּהֵא", "אוֹ", "אָבִיהָ", "אוֹ", "אִמָּהּ", "מִיִּשְׂרָאֵל."]) ∧
    (paternal f ≠ eitherParent f m ↔ f = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

theorem consequence (d y : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 71).take 10 = ["גִּיּוֹרֶת", "שֶׁנִּתְגַּיְירָה", "פְּחוּתָה", "מִבַּת", "שָׁלֹשׁ", "שָׁנִים", "וְיוֹם", "אֶחָד", "כְּשֵׁירָה", "לִכְהוּנָּה."]) ∧
    (d < y+1 ↔ d ≤ y) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ParentageReadings
