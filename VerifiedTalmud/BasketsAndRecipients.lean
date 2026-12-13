import VerifiedTalmud.Catalog
/-! 3:4:6. The reported limit of one basket per recipient gives a different result for a hundred equal units taken together by one person and one taken by each of a hundred people. When each recipient takes at least one unit and the limit is one per person, all the units are doubtful precisely when there are as many recipients as units. This concerns the initial allocation. -/
namespace Talmud.BasketsAndRecipients
open Catalog

def words : List String := ["רִבִּי", "חִיָיא", "בַּר", "בּוּן", "בְּשֵׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָא", "לֹא", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "אֶלָּא", "כְדֵי", "קוּפָּתוֹ.", "הִפְקִיד", "אֶצְלוֹ", "שְׁתַּיִם", "אַחַת", "דְּמַאי", "וְאַחַת", "וַדַּאי.", "בְּקַיָימוֹת", "אֲבָל", "אִם", "נֶאֶכְלָה", "הָרִאשׁוֹנָה", "הַשְּׁנִיָּיה", "דְּמַאי.", "נָטְלוּ", "מִמֶּנּוּ", "מֵאָה", "בְנֵי", "אָדָם", "מֵאָה", "סְאִין", "בַּת", "אַחַת", "כָּל", "אֶחָד", "וְאֶחָד", "מְתַקֵּן", "דְּמַאי.", "נְתָנוּם", "לְאָדָם", "אַחֵר", "כְּבָר", "נִרְאוּ", "לִהְיוֹת", "וַדַּאי.", "נָטַל", "מִמֶּנּוּ", "אָדָם", "אֶחָד", "כַּמָּה", "סְאִין", "בַּת", "אַחַת", "הָרִאשׁוֹנָה", "דְּמַאי", "וְהַשְּׁאָר", "וַדַּאי.", "נְתָנָם", "לְמָאֵה", "בְנֵי", "אָדָם", "כְּבָר", "נִרְאוּ", "לִהְיוֹת", "וַדַּאי.", "וְהָתַנִּי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בְּשֵׁם", "רִבִּי", "טַרְפוֹן", "עָשׂוּ", "פֵּירוֹת", "יִשְׂרָאֵל", "זֶה", "כְפֵירוֹת", "כּוּתִי", "זֶה", "דְמַאי.", "עוֹד", "הִיא", "לֹא", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "אֶלָּא", "עַד", "כְּדֵי", "קוּפָּתוֹ."]

def certain (units recipients : Nat) := units - recipients

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 5).take 4 = ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 76).take 2 = ["רִבִּי", "טַרְפוֹן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 32).take 12 = ["מֵאָה", "בְנֵי", "אָדָם", "מֵאָה", "סְאִין", "בַּת", "אַחַת", "כָּל", "אֶחָד", "וְאֶחָד", "מְתַקֵּן", "דְּמַאי."] ∧
     (words.drop 51).take 12 = ["נָטַל", "מִמֶּנּוּ", "אָדָם", "אֶחָד", "כַּמָּה", "סְאִין", "בַּת", "אַחַת", "הָרִאשׁוֹנָה", "דְּמַאי", "וְהַשְּׁאָר", "וַדַּאי."]) ∧
    (certain 100 1 = 99 ∧ certain 100 100 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n r : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 88).take 8 = ["לֹא", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "אֶלָּא", "עַד", "כְּדֵי", "קוּפָּתוֹ."]) ∧
    (r ≤ n → (certain n r = 0 ↔ r = n)) := by
  refine ⟨by decide, ?_⟩
  unfold certain
  omega

end Talmud.BasketsAndRecipients
