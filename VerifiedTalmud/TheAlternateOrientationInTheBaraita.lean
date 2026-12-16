import VerifiedTalmud.Catalog
/-! 7:1:4. Represent the alternative roasting account by ordered endpoints. Reversal gives the order of the opening mishna. The baraita teacher remains unnamed. The two-end model tracks orientation alone. The second turn tests the model and is not an additional instruction in the text. -/
namespace Talmud.TheAlternateOrientationInTheBaraita
open Catalog

def words : List String := ["אִית", "תַּנָּיֵי", "תַנֵּי.", "תּוֹחְבוֹ", "מִבֵּית", "נְקוּבָתוֹ", "עַד", "שֶׁהוּא", "מַגִּיעַ", "לְתוֹךְ", "פִּיו.", "עַל", "דַּעְתֵּיהּ", "דְּהָדֵין", "תַּנָּיָיה", "בַרְיָיה", "חוֹזֵר", "וְהוֹפְכוֹ."]

inductive End1157 where
  | mouth | rear
  deriving DecidableEq
open End1157
def turn1157 (p : End1157 × End1157) := (p.2,p.1)
abbrev initial1157 := (rear,mouth)

theorem textualCase  :
    ((words.drop 3).take 8 = ["תּוֹחְבוֹ", "מִבֵּית", "נְקוּבָתוֹ", "עַד", "שֶׁהוּא", "מַגִּיעַ", "לְתוֹךְ", "פִּיו."] ∧
     (words.drop 11).take 7 = ["עַל", "דַּעְתֵּיהּ", "דְּהָדֵין", "תַּנָּיָיה", "בַרְיָיה", "חוֹזֵר", "וְהוֹפְכוֹ."]) ∧
    (turn1157 initial1157 = (mouth,rear) ∧ turn1157 initial1157 ≠ initial1157) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : End1157 × End1157) :
    ((words.drop 16).take 2 = ["חוֹזֵר", "וְהוֹפְכוֹ."]) ∧
    (turn1157 (turn1157 p) = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> rfl

end Talmud.TheAlternateOrientationInTheBaraita
