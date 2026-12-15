import VerifiedTalmud.Catalog
/-! 5:1:2–3. The Mishnah speaks of the same roof; to another roof it is forbidden if the roofs are not level, permitted if they are. The flags mark the same roof and a level roof. Rav Jeremiah (left unnamed: no catalog entry for this spelling) in the name of Rav: one may spread a mat over rows of bricks on the Sabbath. The flag marks the Sabbath. -/
namespace Talmud.LoweringProduceAndSpreadingAMat
open Catalog

def paragraph2 : List String := ["הלכה:", "מַשִּׁילִין", "פֵּירוֹת", "דֶּרֶךְ", "אֲרוּבָּה", "בְּיוֹם", "טוֹב", "כול׳.", "מַתְנִיתָה", "בְאוֹתוֹ", "הַגָּג.", "אֲבָל", "בְּגָג", "אַחֵר", "אָסוּר.", "בְּשֶׁאֵינוֹ", "שָׁוֶה.", "אֲבָל", "אִם", "הָיָה", "שָׁוֶה", "מוּתָּר.", "תַּנֵּי.", "הָיָה", "שָׁם", "חַלּוֹן", "מַשְׁחִילִין", "דֶּרֶךְ", "חַלּוֹן."]
def paragraph3 : List String := ["רַב", "יִרְמְיָה", "בְשֵׁם", "רַב.", "פּוֹרְסִין", "מַחֲצֶלֶת", "עַל", "גַּבֵּי", "שַׁיפוּף", "שֶׁל", "לְבֵינִים", "בַּשַּׁבָּת."]

def words : List String := paragraph2 ++ paragraph3
abbrev mayLower (sameRoof level : Bool) : Bool := sameRoof || level
abbrev maySpread (p : Person) (shabbat : Bool) : Bool := decide (p = «rav») || !shabbat

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 31).take 2 = ["בְשֵׁם", "רַב."]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 8).take 9 = ["מַתְנִיתָה", "בְאוֹתוֹ", "הַגָּג.", "אֲבָל", "בְּגָג", "אַחֵר", "אָסוּר.", "בְּשֶׁאֵינוֹ", "שָׁוֶה."]) ∧
    (mayLower true l = true ∧ mayLower false l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 29).take 12 = ["רַב", "יִרְמְיָה", "בְשֵׁם", "רַב.", "פּוֹרְסִין", "מַחֲצֶלֶת", "עַל", "גַּבֵּי", "שַׁיפוּף", "שֶׁל", "לְבֵינִים", "בַּשַּׁבָּת."]) ∧
    (maySpread «rav» s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LoweringProduceAndSpreadingAMat
