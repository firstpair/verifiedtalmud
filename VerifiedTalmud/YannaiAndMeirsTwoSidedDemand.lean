import VerifiedTalmud.Catalog
/-! 4:1:2. Read Rabbi Meir’s dilemma as requiring one of two deliveries. Refusing both never satisfies it, and a choice of delivery indifferent to the ownership answer works for both only if both demands are met. Within the two alternatives, observing the outcome distinguishes ownership precisely when one delivery alone was made. Rabbi Yudan’s pledge qualification is outside that binary model. -/
namespace Talmud.YannaiAndMeirsTwoSidedDemand
open Catalog

def words : List String := ["הלכה:", "שׁוֹר", "שֶׁנָּגַח", "אַרְבָּעָה", "וַחֲמִשָּׁה", "שְׁוָורִין", "כול׳.", "אָמַר", "רִבִּי", "יַנַּאי.", "בָּא", "עָלָיו", "רִבִּי", "מֵאִיר", "מִשְּׁנֵי", "צְדָדִין.", "מַה", "נַפְשֵׁךְ.", "שֶׁלָּךְ", "הוּא", "תְּנֵיהוּ", "לוֹ.", "אֵינוֹ", "שֶׁלָּךְ", "תְּנֵיהוּ", "לִי", "שֶׁאַגְבֶּנּוּ.", "וְלֹא", "כֵן", "אָמַר", "רִבִּי", "לָעְזָר.", "שְׁמִירַת", "נְזָקִין", "כִּשְׁמִירַת", "קִנְיָין.", "אָמַר", "לֵיהּ", "רִבִּי", "יוּדָן.", "וּמְסָרוֹ", "לוֹ", "לִנְזָקָיו", "וְאֵינוֹ", "אֶלָּא", "כְּמַשְׁכּוֹן", "בְּיָדוֹ."]

def release (own toHim toMe : Bool) := if own then toHim else toMe

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 8).take 2 = ["רִבִּי", "יַנַּאי."]) else
  if p = «rabbi-meir» then decide ((words.drop 12).take 2 = ["רִבִּי", "מֵאִיר"]) else
  if p = «rabbi-yudan» then decide ((words.drop 38).take 2 = ["רִבִּי", "יוּדָן."]) else
  false

theorem textualCase (x y : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yudan» = true ∧
     (words.drop 18).take 4 = ["שֶׁלָּךְ", "הוּא", "תְּנֵיהוּ", "לוֹ."] ∧
     (words.drop 22).take 5 = ["אֵינוֹ", "שֶׁלָּךְ", "תְּנֵיהוּ", "לִי", "שֶׁאַגְבֶּנּוּ."]) ∧
    ((release true x y = true ∧ release false x y = true) ↔ x = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence (x y : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yudan» = true ∧
     (words.drop 16).take 2 = ["מַה", "נַפְשֵׁךְ."] ∧
     (words.drop 22).take 5 = ["אֵינוֹ", "שֶׁלָּךְ", "תְּנֵיהוּ", "לִי", "שֶׁאַגְבֶּנּוּ."] ∧
     (words.drop 43).take 4 = ["וְאֵינוֹ", "אֶלָּא", "כְּמַשְׁכּוֹן", "בְּיָדוֹ."]) ∧
    (release true x y ≠ release false x y ↔ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.YannaiAndMeirsTwoSidedDemand
