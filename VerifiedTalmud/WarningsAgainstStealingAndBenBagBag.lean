import VerifiedTalmud.Catalog
/-! 8:3:2. “Do not steal even to pay double”, or four or five. Code: a thief pays double, and fourfold (at least) for a slaughtered or sold animal. The flags mark that the property is his own and that he would be seen as stealing. He may not take his own from the thief in a way that makes him look like a thief. Ben Bagbag is taken to be the catalog’s Yoḥanan ben Bag Bag. -/
namespace Talmud.WarningsAgainstStealingAndBenBagBag
open Catalog

def words : List String := ["הלכה:", "גָּנַב", "מִשֶּׁלְּאָבִיו", "כול׳.", "אַזְהָרָה", "לַגְּנֵיבָה", "הָרִאשׁוֹנָה", "מְנַיִין.", "לֹא", "תִּגְנוֹבוּ.", "אַזְהָרָה", "לַגְּנֵיבָה", "שְׁנִיָיה", "מְנַיִין.", "לֹא", "תִּגְנוֹבוּ.", "לֹא", "תִּגְנוֹבוּ", "עַל", "מְנָת", "לְמַקֵּט.", "לֹא", "תִּגְנוֹבוּ", "עַל", "מְנָת", "לְשַׁלֵּם", "תַּשְׁלוּמֵי", "כֶפֶל.", "עַל", "מְנָת", "לְשַׁלֵּם", "תַּשְׁלוּמֵי", "אַרְבָּעָה", "וַחֲמִשָּׁה.", "בֶּן", "בַּגְבָּג", "אוֹמֵר.", "לֹא", "תִגְנוֹב", "אֶת", "שֶׁלָּךְ", "מֵאַחַר", "הַגַּנָּב.", "שֶׁלֹּא", "תֵרָאֶה", "גוֹנֵב."]

abbrev restitution (double : Bool) (animalSold : Bool) : Nat := if animalSold then 4 else if double then 2 else 1
abbrev mayTakeBackOpenly (ownProperty seenAsThief : Bool) : Bool := ownProperty && !seenAsThief

def inPassage (p : Person) : Bool :=
  if p = «yochanan-ben-bag-bag» then decide ((words.drop 34).take 2 = ["בֶּן", "בַּגְבָּג"]) else
  false

theorem textualCase  :
    (inPassage «yochanan-ben-bag-bag» = true ∧
     (words.drop 21).take 7 = ["לֹא", "תִּגְנוֹבוּ", "עַל", "מְנָת", "לְשַׁלֵּם", "תַּשְׁלוּמֵי", "כֶפֶל."]) ∧
    (restitution true false = 2 ∧ restitution true true = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o s : Bool) :
    (inPassage «yochanan-ben-bag-bag» = true ∧
     (words.drop 37).take 6 = ["לֹא", "תִגְנוֹב", "אֶת", "שֶׁלָּךְ", "מֵאַחַר", "הַגַּנָּב."]) ∧
    (mayTakeBackOpenly o s = true ↔ o = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

end Talmud.WarningsAgainstStealingAndBenBagBag
