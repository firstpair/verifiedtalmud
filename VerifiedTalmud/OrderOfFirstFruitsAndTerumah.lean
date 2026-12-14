import VerifiedTalmud.Catalog
/-! 3:3:11–12. A true flag stands for the view that departing from the order is a transgression. The question in this paragraph is left open. A true flag marks the Rabbis and a false flag Abba Penimon, who has no catalog entry. -/
namespace Talmud.OrderOfFirstFruitsAndTerumah
open Catalog

def paragraph11 : List String := ["רִבִּי", "שְׁמוּאֵל", "בַּר", "אַבָּא", "בָּעֵי", "מַעֲשֵׂר", "רִאשׁוֹן", "שֶׁהִקְדִּימוֹ", "שִׁיבֳּלִין", "עוֹבֵר", "אוֹ", "אֵינוֹ", "עוֹבֵר", "אֶלָּא", "עַל", "סֵדֶר."]
def paragraph12 : List String := ["תַּנִּיָין", "קוֹמֵי", "דְרִבִּי", "אַבָּהוּ", "תְּרוּמָה", "אֵינָהּ", "מְעַכֶּבֶת", "אֶת", "הַבִּיכּוּרִין.", "אָמַר", "לוֹן", "דְּאַבָּא", "פַּנַימוֹן", "הִיא.", "רִבִּי", "יוֹסֵי", "בָּעֵי", "הֵיְידָא", "דְּאַבָּא", "פַּנַּימוֹן.", "אָמַר", "לֵיהּ", "רִבִּי", "מָנָא", "שְׁמָעִית", "אַבָּא", "תַנֵּי", "בִּיכּוּרִים", "בִּימִינוֹ", "וּתְרוּמָה", "בִשְׂמֹאלוֹ.", "אִית", "תַּנָּיֵי", "תַנֵּי", "עוֹבֵר", "אִית", "תַּנָּיֵי", "תַנֵּי", "אֵינוֹ", "עוֹבֵר.", "מָאן", "דָּמַר", "עוֹבֵר", "רַבָּנִין.", "מָאן", "דָּמַר", "אֵינוֹ", "עוֹבֵר", "אַבָּא", "פַּנַימוֹן."]

def words : List String := paragraph11 ++ paragraph12
abbrev transgresses (rabbis : Bool) := rabbis

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 19).take 1 = ["אַבָּהוּ"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 30).take 3 = ["רִבִּי", "יוֹסֵי", "בָּעֵי"]) else
  if p = «rabbi-mana-(ii)» then decide ((words.drop 39).take 1 = ["מָנָא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 5).take 8 = ["מַעֲשֵׂר", "רִאשׁוֹן", "שֶׁהִקְדִּימוֹ", "שִׁיבֳּלִין", "עוֹבֵר", "אוֹ", "אֵינוֹ", "עוֹבֵר"]) ∧
    (transgresses a ≠ transgresses b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 56).take 4 = ["מָאן", "דָּמַר", "עוֹבֵר", "רַבָּנִין."] ∧
     (words.drop 60).take 6 = ["מָאן", "דָּמַר", "אֵינוֹ", "עוֹבֵר", "אַבָּא", "פַּנַימוֹן."]) ∧
    (transgresses r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.OrderOfFirstFruitsAndTerumah
