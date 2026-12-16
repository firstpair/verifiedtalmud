import VerifiedTalmud.Catalog
/-! 3:3:3. Follow the aligned edition’s assignment of the pronouns. The preceding discussion concerns impure dough, and the latter comparison is with heave vegetables. None indicates that the rabbis of Caesarea pose the legume comparison without an answer here. It gives no classification of legumes as food. -/
namespace Talmud.FoodFitnessAndTheCaesareanQuestion
open Catalog

def words : List String := ["מַה", "בֵּינָהּ", "לִקְנִיבַת", "יָרָק", "שֶׁלִּתְרוּמָה.", "זוֹ", "רְאוּיָה", "לַאֲכִילָה.", "וְזוֹ", "אֵינָהּ", "רְאוּיָה", "לַאֲכִילָה.", "רַבָּנִין", "דְּקַיְסָרִין", "בְּעָיָין.", "מַה", "בֵּינָהּ", "לְבוֹרֵר", "קִטְנִית", "בְּיוֹם", "טוֹב."]

inductive Case1153 where
  | dough | greens | legumes
  deriving DecidableEq
open Case1153
def answer1153 : Case1153 → Option Bool
  | dough => some false
  | greens => some true
  | legumes => none

theorem textualCase  :
    ((words.drop 0).take 12 = ["מַה", "בֵּינָהּ", "לִקְנִיבַת", "יָרָק", "שֶׁלִּתְרוּמָה.", "זוֹ", "רְאוּיָה", "לַאֲכִילָה.", "וְזוֹ", "אֵינָהּ", "רְאוּיָה", "לַאֲכִילָה."]) ∧
    (answer1153 greens = some true ∧ answer1153 dough = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Case1153) :
    ((words.drop 12).take 9 = ["רַבָּנִין", "דְּקַיְסָרִין", "בְּעָיָין.", "מַה", "בֵּינָהּ", "לְבוֹרֵר", "קִטְנִית", "בְּיוֹם", "טוֹב."]) ∧
    (answer1153 c = none ↔ c = legumes) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FoodFitnessAndTheCaesareanQuestion
