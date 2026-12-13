import VerifiedTalmud.Catalog
/-! 5:2:13. With base the amount of the added fifth, extending the rule in the second recitation changes the payment only on fourth-year fruit with a positive supplement. For one redemption of each kind with the same added fifth, extending the rule to the second category doubles the total supplement. -/
namespace Talmud.FourthYearFruitAndTwoRedemptions
open Catalog

def words : List String := ["תַּנֵּי", "רִבִּי", "אַיְיבוּ", "בַּר", "נַגָּרִי", "קוֹמֵי", "רִבִּי", "לָא", "דְּרִבִּי", "יִשְׁמָעֵאל", "אִם", "גָּאֹל", "יִגְאַל", "אִישׁ", "מִמַּעַשְׂרוֹ", "חֲמִישִּׁיתוֹ", "יוֹסֵף", "עָלָיו.", "פְּרָט", "לְנֶטַע", "רְבָעִי", "שֶׁאֵין", "חַיָיבִין", "עָלָיו", "חוֹמֶשׁ.", "חָזַר", "וְתַנָּא", "קוֹמוֹי", "שְׁתֵּי", "גְאוּלּוֹת", "הֵן", "אַחַת", "לְמַעֲשֵׂר", "שֵׁינִי", "וְאַחַת", "לְנֶטַע", "רְבָעִי."]

def supplement (both fruit : Bool) (base : Nat) := if both || !fruit then base else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 9).take 1 = ["יִשְׁמָעֵאל"]) else
  false

theorem textualCase (f : Bool) (n : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 18).take 7 = ["פְּרָט", "לְנֶטַע", "רְבָעִי", "שֶׁאֵין", "חַיָיבִין", "עָלָיו", "חוֹמֶשׁ."] ∧
     (words.drop 28).take 9 = ["שְׁתֵּי", "גְאוּלּוֹת", "הֵן", "אַחַת", "לְמַעֲשֵׂר", "שֵׁינִי", "וְאַחַת", "לְנֶטַע", "רְבָעִי."]) ∧
    (supplement true f n ≠ supplement false f n ↔ f = true ∧ n > 0) := by
  refine ⟨by decide, ?_⟩
  cases f <;> simp [supplement] <;> omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 31).take 6 = ["אַחַת", "לְמַעֲשֵׂר", "שֵׁינִי", "וְאַחַת", "לְנֶטַע", "רְבָעִי."]) ∧
    (supplement true true n + supplement true false n = 2 * (supplement false true n + supplement false false n)) := by
  refine ⟨by decide, ?_⟩
  unfold supplement
  simp
  omega

end Talmud.FourthYearFruitAndTwoRedemptions
