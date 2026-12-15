import VerifiedTalmud.Catalog
/-! 1:2:6–7. The first coordinate is renewed grave marking after the Adar marks were washed away. Plant growth is independent. The second coordinate represents inspection after a late season prevented recognition of plants in Adar. -/
namespace Talmud.RepeatingTheAdarPublicTasks
open Catalog

def paragraph6 : List String := ["וּמְצַיְּינִין", "עַל", "הַקְּבָרוֹת.", "לֹא", "כְבָר", "צִיְינוּ", "מֵאֲדָר.", "תִּיפְתָּר", "שֶׁיָּרַד", "שֶׁטֶף", "שֶׁלְגְּשָׁמִים", "וּשְׁטָפוֹ."]
def paragraph7 : List String := ["וְיוֹצְאִין", "אַף", "עַל", "הַכִּלְאָיִם.", "לֹא", "כְבָר", "יָצְאוּ", "בָאֲדָר.", "תִּיפְתָּר", "שֶׁהָיְתָה", "הַשָּׁנָה", "אֲפֵילָה", "וְאֵין", "הַצְּמָחִים", "נִיכָּרִין."]

def words : List String := paragraph6 ++ paragraph7
abbrev repeatTasks (washed late : Bool) := (washed,late)

theorem textualCase (l : Bool) :
    ((words.drop 0).take 3 = ["וּמְצַיְּינִין", "עַל", "הַקְּבָרוֹת."] ∧
     (words.drop 7).take 5 = ["תִּיפְתָּר", "שֶׁיָּרַד", "שֶׁטֶף", "שֶׁלְגְּשָׁמִים", "וּשְׁטָפוֹ."]) ∧
    ((repeatTasks true l).1 = true ∧ (repeatTasks false l).1 = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (w l : Bool) :
    ((words.drop 12).take 4 = ["וְיוֹצְאִין", "אַף", "עַל", "הַכִּלְאָיִם."] ∧
     (words.drop 20).take 7 = ["תִּיפְתָּר", "שֶׁהָיְתָה", "הַשָּׁנָה", "אֲפֵילָה", "וְאֵין", "הַצְּמָחִים", "נִיכָּרִין."]) ∧
    ((repeatTasks w l).1 ≠ (repeatTasks w l).2 ↔ w ≠ l) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> decide

end Talmud.RepeatingTheAdarPublicTasks
