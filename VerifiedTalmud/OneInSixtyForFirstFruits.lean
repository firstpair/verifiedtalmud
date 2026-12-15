import VerifiedTalmud.Catalog
/-! 3:1:3–4. He asks whether the first fruits of a grafted branch permit what is budding; the theorem records only the ratio of sixty from the next paragraph, which governs these gifts. His list has five items, two more than the anonymous list. -/
namespace Talmud.OneInSixtyForFirstFruits
open Catalog

def paragraph3 : List String := ["רִבִּי", "זְעִירָא", "בָּעֵי.", "בִּיכּוּרֵי", "יִיחוּר", "מַהוּ", "שֶׁיַּתִירוּ", "חֲנָטוֹ."]
def paragraph4 : List String := ["תַּנֵּי", "הַבִּיכּוּרִים", "אֶחָד", "מִשִּׁשִּׁים.", "רֵאשִׁית", "הַגֵּז", "אֶחָד", "מִשִּׁשִּׁים.", "תְּרוּמָה", "טְמֵיאָה", "אֶחָד", "מִשִּׁשִּׁים.", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל", "הַבִּיכּוּרִים", "אֶחָד", "מִשִּׁשִּׁים.", "פֵּיאָה", "אֶחָד", "מִשִּׁשִּׁים.", "רֵאשִׁית", "הַגֵּז", "אֶחָד", "מִשִּׁשִּׁים.", "תְּרוּמָה", "טְמֵיאָה", "אֶחָד", "מִשִּׁשִּׁים.", "תְּרוּמָה", "שֶׁאֵין", "הַכֹּהֲנִים", "מַקְפִּידִין", "עָלֶיהָ", "אֶחָד", "מִשִּׁשִּׁים.", "מַה", "אִית", "לָךְ.", "כְּגוֹן", "תְּרוּמַת", "הַכְּלֵיסִין", "וְהֶחָרוּבִין", "וּשְׂעוֹרִין", "שֶׁבְּאֶדּוֹם."]

def words : List String := paragraph3 ++ paragraph4
abbrev neutralizedBy : Nat := 60
abbrev ishmaelList : List String := ["first fruits","peah","first shearing","impure heave","heave not cared for"]

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 21).take 2 = ["רִבִּי", "יִשְׁמָעֵאל"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 3).take 5 = ["בִּיכּוּרֵי", "יִיחוּר", "מַהוּ", "שֶׁיַּתִירוּ", "חֲנָטוֹ."]) ∧
    (neutralizedBy = 60) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 20).take 6 = ["תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל", "הַבִּיכּוּרִים", "אֶחָד", "מִשִּׁשִּׁים."]) ∧
    (ishmaelList.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneInSixtyForFirstFruits
