import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3:9:2. Follow the aligned reading of נתן as Nathan beside Hoshaia. Preserve the separate opening report by La in Yannai’s name. The juxtaposition alone supplies no direction of transmission between the two closing names. Hold the stated breadth condition fixed. Read “as far as desired” as permitting any extent within a chosen available length. For any proposed uniform bound choose a longer available length. -/
namespace Talmud.TheClosingWordsAboutHouseDivision
open Catalog

def words : List String := ["הלכה:", "זִיז", "עַד", "טֶפַח", "יֵשׁ", "לוֹ", "חֲזָקָה", "כול׳.", "רִבִּי", "לָא", "בְשֵׁם", "רִבִּי", "יַנַּאי.", "זִיז", "הַיּוֹצֵא", "[עַד]", "טֶפַח", "מוֹצִיאוֹ", "אַתְּ", "אֲפִילוּ", "כַמָּה.", "לִמְשׁוֹךְ", "כַּמָּה.", "נָתַן", "ר׳", "הוֹשַׁעְיָה.", "בְּחוֹלֵק", "אֶת", "בֵּיתוֹ."]


def namesInClose : List Person := [«nathan-house-division»,«rabbi-oshaya»]
def transmission : List Person := [«rabbi-ila-jerusalem»,«rabbi-yannai»]
def extendsTo (n d : Nat) := d ≤ n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 8).take 2 = ["רִבִּי", "לָא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 10).take 3 = ["בְשֵׁם", "רִבִּי", "יַנַּאי."]) else
  if p = «nathan-house-division» then decide ((words.drop 23).take 1 = ["נָתַן"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 24).take 2 = ["ר׳", "הוֹשַׁעְיָה."]) else
  false

theorem twoPairs :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «nathan-house-division» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 8).take 5 = ["רִבִּי", "לָא", "בְשֵׁם", "רִבִּי", "יַנַּאי."] ∧
     (words.drop 23).take 6 = ["נָתַן", "ר׳", "הוֹשַׁעְיָה.", "בְּחוֹלֵק", "אֶת", "בֵּיתוֹ."]) ∧
    ((transmission ++ namesInClose).Nodup ∧ namesInClose.length = 2 ∧ (words.drop 26).length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem noFixedLength (limit : Nat) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 13).take 10 = ["זִיז", "הַיּוֹצֵא", "[עַד]", "טֶפַח", "מוֹצִיאוֹ", "אַתְּ", "אֲפִילוּ", "כַמָּה.", "לִמְשׁוֹךְ", "כַּמָּה."]) ∧
    (∃ n d : Nat, extendsTo n d ∧ limit < d) := by
  refine ⟨by decide, ?_⟩
  exact ⟨limit+1,limit+1,Nat.le_refl _,Nat.lt_succ_self _⟩

end Talmud.TheClosingWordsAboutHouseDivision
