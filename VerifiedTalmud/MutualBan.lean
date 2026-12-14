import VerifiedTalmud.Catalog
/-! 5:4:1–2. The pair gives the status of the speaker and of the other person. Each formula forbids one side. The principle is cited for one of the two views about which declaration is addressed. -/
namespace Talmud.MutualBan
open Catalog

def paragraph1 : List String := ["משנה:", "הֲרֵינִי", "עָלֶיךָ", "חֵרֶם", "הַמּוּדָּר", "אָסוּר.", "הֲרֵי", "אַתְּ", "עָלַי", "חֵרֶם", "הַנּוֹדֵר", "אָסוּר.", "הֲרֵינִי", "עָלֶיךָ", "וְאַתְּ", "עָלַי", "שְׁנֵיהֶן", "אֲסוּרִין.", "וּשְׁנֵיהֶן", "מוּתָּרִין", "בְּדָבָר", "שֶׁלְּעוֹלֵי", "בָבֵל", "וַאֲסוּרִין", "בְּדָבָר", "שֶׁלְּאוֹתָהּ", "הָעִיר."]
def paragraph2 : List String := ["הלכה:", "הֲרֵינִי", "עָלֶיךָ", "חֵרֶם", "כול׳.", "קוֹנָם", "שֶׁאֵינִי", "נֶהֱנֶה", "לָךְ", "לְנִשְׁאַל", "לוֹ", "עָלֶיךָ.", "נִשְׁאַל", "עַל", "הָרִאשׁוֹן", "וְאֵינוֹ", "נִשְׁאַל", "עַל", "הַשֵּׁינִי.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "נִשְׁאַל", "בֵּין", "עַל", "הָרִאשׁוֹן", "בֵּין", "עַל", "הַשֵּׁינִי.", "שְׁמוּאֵל", "בְּרֵיהּ", "דְּרִבִּי", "יוֹסֵף", "בֵּירִבִּי", "בּוּן", "אָמַר.", "כְּמָאן", "דְּאָמַר.", "לְאַחַר", "הָאִיסָּר.", "בְּרַם", "כְּמָאן", "דְּאָמַר.", "לְאַחַר", "הַנֵּדֶר.", "נֶדֶר", "שֶׁבָּטַל", "מִקְצָתוֹ", "בָטַל", "כּוּלּוֹ."]

def words : List String := paragraph1 ++ paragraph2
abbrev bans (iOnYou youOnMe : Bool) : Bool × Bool := (youOnMe, iOnYou)
abbrev stands (partReleased : Bool) := !partReleased

def inPassage (p : Person) : Bool :=
  if p = «rebbi-samuel-b-rebbi-yose-b-rebbi-abun» then decide ((words.drop 56).take 6 = ["שְׁמוּאֵל", "בְּרֵיהּ", "דְּרִבִּי", "יוֹסֵף", "בֵּירִבִּי", "בּוּן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rebbi-samuel-b-rebbi-yose-b-rebbi-abun» = true ∧
     (words.drop 12).take 6 = ["הֲרֵינִי", "עָלֶיךָ", "וְאַתְּ", "עָלַי", "שְׁנֵיהֶן", "אֲסוּרִין."]) ∧
    (bans a b = (true,true) ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «rebbi-samuel-b-rebbi-yose-b-rebbi-abun» = true ∧
     (words.drop 72).take 5 = ["נֶדֶר", "שֶׁבָּטַל", "מִקְצָתוֹ", "בָטַל", "כּוּלּוֹ."]) ∧
    (stands r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MutualBan
