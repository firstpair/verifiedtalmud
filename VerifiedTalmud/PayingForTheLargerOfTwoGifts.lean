import VerifiedTalmud.Catalog
/-! 3:1:7. Use comparable values for the two gifts. Subtracting the larger payment leaves the value of the smaller gift. Model the inference from the smaller measure using common valuation and bound the refund by the total so natural subtraction cannot truncate an overpayment. -/
namespace Talmud.PayingForTheLargerOfTwoGifts
open Catalog

def words : List String := ["כֵּיצַד", "הוּא", "עוֹשֶה", "נוֹתֵן", "שְׁתֵּיהֶן", "לַכֹּהֵן", "וְהַכֹּהֵן", "נוֹתֵן", "לוֹ", "דְמֵי", "אַחַת", "מֵהֶן.", "אֵי", "זוֹ", "מֵהֶן", "נוֹתֵן", "לוֹ.", "דְּמֵי", "גְדוֹלָה.", "דְמֵי", "קְטַנָּה.", "מֵהַהֵן", "דְתַנִּינָן", "מְדַמְּעוֹת", "כִּקְטַנָּה", "שֶׁבִּשְׁתֵּיהֶן.", "הָדָא", "אָמְרָה", "דְּמֵי", "גְדוֹלָה", "נוֹתֵן", "לוֹ."]

abbrev retained439 (a b refund : Nat) := a+b-refund

theorem textualCase (a b : Nat) :
    ((words.drop 3).take 9 = ["נוֹתֵן", "שְׁתֵּיהֶן", "לַכֹּהֵן", "וְהַכֹּהֵן", "נוֹתֵן", "לוֹ", "דְמֵי", "אַחַת", "מֵהֶן."]) ∧
    (retained439 a b (max a b) = min a b) := by
  refine ⟨by decide, ?_⟩
  unfold retained439; omega

theorem consequence (a b r : Nat) :
    ((words.drop 23).take 3 = ["מְדַמְּעוֹת", "כִּקְטַנָּה", "שֶׁבִּשְׁתֵּיהֶן."] ∧
     (words.drop 28).take 4 = ["דְּמֵי", "גְדוֹלָה", "נוֹתֵן", "לוֹ."]) ∧
    (r ≤ a+b → (retained439 a b r = min a b ↔ r = max a b)) := by
  refine ⟨by decide, ?_⟩
  unfold retained439; omega

end Talmud.PayingForTheLargerOfTwoGifts
