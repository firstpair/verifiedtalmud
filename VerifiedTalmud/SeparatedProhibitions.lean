import VerifiedTalmud.Catalog
/-! 11:1:11. Two distinct prohibitions under one expression of karet. -/
namespace Talmud.SeparatedProhibitions
open Catalog

def words : List String := ["רִבִּי", "אַבָּהוּ", "רִבִּי", "לָעְזָר", "בְשֵׁם", "רִבִּי", "הוֹשַׁעְיָה.", "שְׁנֵי", "לָאוִין", "וְכָרֶת", "אֶחָד", "לָאוִין", "חוֹלְקִין", "כְּרִיתוּת.", "מַאי", "טַעֲמָא", "עַל", "בְּשַׂר", "אָדָם", "לֹא", "יִיסָךְ", "וּבְמַתְכּוּנְתָּהּ", "לֹא", "תַעֲשׂוּ", "כָּמוֹהוּ.", "וּכְתִיב", "אִישׁ", "אֲשֶׁר", "יִרְקַח", "כָּמוֹהוּ.", "הֲרֵי", "כָאן", "שְׁנֵי", "לָאוִין", "וְכָרֶת", "אֶחָד.", "לָאוִין", "חוֹלְקִין", "כְּרִיתוּת."]

def units (a b c : Person) (apply compound : Bool) :=
  if (a,b,c) = («rabbi-abahu»,«rabbi-elazar-b-pedat»,«rabbi-oshaya») then apply.toNat + compound.toNat else 0
theorem framing : (words.drop 11).take 3 = words.drop 36 ∧ words[19]? = words[22]? ∧
    words[19]? = some "לֹא" ∧ units «rabbi-abahu» «rabbi-elazar-b-pedat» «rabbi-oshaya» true true = 2 := by decide
theorem both (x y : Bool) : units «rabbi-abahu» «rabbi-elazar-b-pedat» «rabbi-oshaya» x y = 2 ↔ x = true ∧ y = true := by
  cases x <;> cases y <;> decide
theorem difference (x y : Bool) :
    units «rabbi-abahu» «rabbi-elazar-b-pedat» «rabbi-oshaya» x y ≠ (x || y).toNat ↔ x = true ∧ y = true := by
  cases x <;> cases y <;> decide

end Talmud.SeparatedProhibitions
