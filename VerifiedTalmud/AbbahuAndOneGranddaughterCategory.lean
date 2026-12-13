import VerifiedTalmud.Catalog
/-! 11:1:9. Rabbi Abbahu treats the two origins as one granddaughter category. Counting distinct descriptions separately would overcount the combined category exactly when both origins occur. This counts headings, not acts or penalties. For three possible descriptions grouped under a single heading, the difference between separate and pooled counts is two precisely when each is represented. -/
namespace Talmud.AbbahuAndOneGranddaughterCategory
open Catalog

def words : List String := ["בְּעוֹן", "קוֹמֶי", "רִבִּי", "אַבָּהוּ.", "בַּת", "בִּתּוֹ", "מִן", "הַנִּישּׂוּאִין.", "בַּת", "בִּתּוֹ", "מִן", "הָאוֹנְסִין.", "אָמַר", "לוֹן", "כָּל", "שֵׁם", "בַּת", "בַּת", "אַחַת.", "בְּעוֹן", "קוֹמֵי", "רִבִּי", "אַבָּהוּ.", "הַבָּא", "עַל", "אִשָּׁה", "וְיָלְדָה", "בַת", "וְאַחַר", "כָּךְ", "בָּא", "בְעָלָהּ.", "חַיָיב", "עָלֶיהָ", "מִשּׁוּם", "אִשָּׁה", "וּבִתָּהּ", "וּבַת", "בִּתָּהּ", "וּבַת", "בְּנָהּ.", "אָמַר", "לוֹן", "שַׁאֲרָה", "הֵנָּה", "זִמָּה", "הִיא.", "כּוּלְּהֹן", "מִשּׁוּם", "זִימָּה."]

def countKinds (a b : Nat) := min 1 a + min 1 b
def pooled (a b : Nat) := min 1 (a+b)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 2 = ["רִבִּי", "אַבָּהוּ."]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 4).take 8 = ["בַּת", "בִּתּוֹ", "מִן", "הַנִּישּׂוּאִין.", "בַּת", "בִּתּוֹ", "מִן", "הָאוֹנְסִין."] ∧
     (words.drop 14).take 5 = ["כָּל", "שֵׁם", "בַּת", "בַּת", "אַחַת."]) ∧
    (countKinds a b > pooled a b ↔ 0 < a ∧ 0 < b) := by
  refine ⟨by decide, ?_⟩
  unfold countKinds pooled
  omega

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 34).take 7 = ["מִשּׁוּם", "אִשָּׁה", "וּבִתָּהּ", "וּבַת", "בִּתָּהּ", "וּבַת", "בְּנָהּ."] ∧
     (words.drop 47).take 3 = ["כּוּלְּהֹן", "מִשּׁוּם", "זִימָּה."]) ∧
    (countKinds a b + min 1 c = pooled (a+b) c + 2 ↔ 0 < a ∧ 0 < b ∧ 0 < c) := by
  refine ⟨by decide, ?_⟩
  unfold countKinds pooled
  omega

end Talmud.AbbahuAndOneGranddaughterCategory
