import VerifiedTalmud.Catalog
/-! 6:1:4. In Rabbi Ḥiyya bar Abba’s question model the total value increase in whole units. If equally divided, either share determines the increase. This assumes no ruling on entitlement. The second question leaves the amount of the remainder open. If it contains an odd number of whole units, equal shares require a subdivision of the unit. -/
namespace Talmud.ChiyyaGainOnMixture
open Catalog

def words : List String := ["רִבִּי", "חִיָיה", "בַּר", "בָּא", "שָׁאַל.", "סְאָה", "חִיטִּין", "שֶׁנָּפְלָה", "לְתוֹךְ", "מֵאָה", "שֶׁלִּשְׂעוֹרִין.", "כֹּהֵן", "וְיִשְׂרָאֵל", "מָהוּ", "שֶׁיְּחַלְּקוּ", "אֶת", "הַשְׁבָח.", "רִבִּי", "יִצְחָק", "בַּר", "טֶבֶלַיי", "שָׁאַל.", "סְאָה", "תְּרוּמָה", "שֶׁנָּפְלָה", "לְתוֹךְ", "מֵאָה", "שֶׁלְּחוּלִין.", "מוֹכֵר", "וְלוֹקֵחַ", "מָהוּ", "שֶׁיְּחַלְּקוּ", "אֶת", "הַשְּׁאָר."]

def balanced (total p q : Nat) := p + q = total ∧ p = q

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 0).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "בָּא"]) else
  false

theorem textualCase (g a b : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 5).take 12 = ["סְאָה", "חִיטִּין", "שֶׁנָּפְלָה", "לְתוֹךְ", "מֵאָה", "שֶׁלִּשְׂעוֹרִין.", "כֹּהֵן", "וְיִשְׂרָאֵל", "מָהוּ", "שֶׁיְּחַלְּקוּ", "אֶת", "הַשְׁבָח."]) ∧
    (balanced g a b → g = 2 * a ∧ g = 2 * b) := by
  refine ⟨by decide, ?_⟩
  unfold balanced
  omega

theorem consequence (n a b : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 22).take 12 = ["סְאָה", "תְּרוּמָה", "שֶׁנָּפְלָה", "לְתוֹךְ", "מֵאָה", "שֶׁלְּחוּלִין.", "מוֹכֵר", "וְלוֹקֵחַ", "מָהוּ", "שֶׁיְּחַלְּקוּ", "אֶת", "הַשְּׁאָר."]) ∧
    (¬ balanced (2*n + 1) a b) := by
  refine ⟨by decide, ?_⟩
  unfold balanced
  omega

end Talmud.ChiyyaGainOnMixture
