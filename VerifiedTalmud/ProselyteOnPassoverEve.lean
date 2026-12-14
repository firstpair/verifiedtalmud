import VerifiedTalmud.Catalog
/-! 8:8:7. The flags record a convert on Passover eve and the view of the House of Hillel. The flags record that the convert’s impurity is biblical and that the blood was poured. Acceptance shows the impurity is not biblical, which is why the reason is called not consistent. -/
namespace Talmud.ProselyteOnPassoverEve
open Catalog

def words : List String := ["מַה", "טַעֲמוֹן", "דְּבֵית", "שַׁמַּי.", "אַתֶּם", "וּשְׁבִיכֶם.", "מַה", "אַתֵּם", "לֹא", "נִטִמֵאתֶם", "עַד", "שֶׁנִּכְנַסְתֶּם", "לַבְּרִית.", "אַף", "שְׁבִיכֶם", "לֹא", "נִטְמְאוּ", "עַד", "שֶׁנִּכְנַס", "לַבְּרִית.", "מַה", "טַעֲמוֹן", "דְּבֵית", "הִלֵּל.", "אַתֶּם", "וּשְׁבִיכֶם.", "מַה", "אַתֵּם", "טְעוּנִין", "הַזָּיָיה", "בַשְּׁלִישִׁי", "וּבַשְּׁבִיעִי.", "אַף", "שְׁבִיכֶם", "טְעוּנִין", "הַזָּיָיה", "בַשְּׁלִישִׁי", "וּבַשְּׁבִיעִי.", "וְאֵינוֹ", "מְחוּוָר.", "דְּאָמַר", "רַב", "חִיָיה", "בַּר", "יוֹסֵף", "גִּידּוּל", "בַּר", "בִּנְיָמִן", "בְּשֵׁם", "רַב.", "מּוֹדֵיי", "בֵית", "הִלֵּל", "שֶׁאִם", "עָבַר", "וְזָרַק", "אֶת", "הַדָּם", "שֶׁהוּרְצָה."]

abbrev sprinkled (convert hillel : Bool) := convert && hillel
abbrev accepted (biblicalImpurity poured : Bool) := poured && !biblicalImpurity

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 41).take 4 = ["רַב", "חִיָיה", "בַּר", "יוֹסֵף"]) else
  if p = «giddul-b-benjamin» then decide ((words.drop 45).take 3 = ["גִּידּוּל", "בַּר", "בִּנְיָמִן"]) else
  if p = «rav» then decide ((words.drop 47).take 3 = ["בִּנְיָמִן", "בְּשֵׁם", "רַב."]) else
  false

theorem textualCase (c h : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «giddul-b-benjamin» = true ∧
     inPassage «rav» = true ∧
     (words.drop 26).take 6 = ["מַה", "אַתֵּם", "טְעוּנִין", "הַזָּיָיה", "בַשְּׁלִישִׁי", "וּבַשְּׁבִיעִי."]) ∧
    (sprinkled c h = true ↔ c = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «giddul-b-benjamin» = true ∧
     inPassage «rav» = true ∧
     (words.drop 50).take 9 = ["מּוֹדֵיי", "בֵית", "הִלֵּל", "שֶׁאִם", "עָבַר", "וְזָרַק", "אֶת", "הַדָּם", "שֶׁהוּרְצָה."]) ∧
    (accepted b true = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ProselyteOnPassoverEve
