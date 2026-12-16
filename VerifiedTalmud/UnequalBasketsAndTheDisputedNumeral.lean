import VerifiedTalmud.Catalog
/-! 7:6:6. The Hebrew token reads sixty. The supplied English gives thirty. Preserve both readings without silently emending either witness. Both reported amounts for the earlier two-hundred case exceed the fifteen specified for one hundred in the later pair. This comparison entails no general formula. -/
namespace Talmud.UnequalBasketsAndTheDisputedNumeral
open Catalog

def words : List String := ["כֵּיצַד", "הוּא", "עוֹשֶׂה", "נוֹטֵל", "עֶשְׂרִים", "תְּאֵנִים", "מֵאֵי", "זוּ", "מֵהֶן", "שֶׁיִּרְצֶה.", "וְכָל", "עֶשֶׂר", "דִּיסַב", "אִית", "בְּהוֹן", "תְּרוּמַת", "מַעֲשֵׂר.", "עַד", "כְדוֹן", "בְּשָׁווֹת.", "הָיָה", "בְזוּ", "מֵאָה", "וּבְזוּ", "מָאתַיִם", "אִם", "לְשֵׁם", "מֵאָה", "הוּא", "נוֹטֵל", "אַחַת", "עֶשְׂרֵה.", "אִם", "לְשֵׁם", "מָאתַיִם", "הוּא", "נוֹטֵל", "ששים", "תְּאֵנִים.", "בְּזוּ", "מֵאָה", "וּבְזוּ", "אֶלֶף", "אִם", "לְשֵׁם", "מֵאָה", "הוּא", "נוֹטֵל", "חֲמֵשׁ", "עֶשְׂרֵה.", "אִם", "לְשֵׁם", "אֶלֶף", "הוּא", "נוֹטֵל", "אֲפִילוּ", "הוּא", "נוֹטֵל", "אֶת", "כּוּלָּהּ", "אֵינוֹ", "מַשְׁלִים."]

abbrev larger372 := words[37]?
abbrev readings372 := [30,60]

theorem textualCase  :
    ((words.drop 32).take 7 = ["אִם", "לְשֵׁם", "מָאתַיִם", "הוּא", "נוֹטֵל", "ששים", "תְּאֵנִים."]) ∧
    (larger372 = some "ששים" ∧ readings372[0]? ≠ readings372[1]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 11 = ["בְּזוּ", "מֵאָה", "וּבְזוּ", "אֶלֶף", "אִם", "לְשֵׁם", "מֵאָה", "הוּא", "נוֹטֵל", "חֲמֵשׁ", "עֶשְׂרֵה."]) ∧
    (∀ n ∈ readings372, 15 < n) := by
  refine ⟨by decide, ?_⟩
  simp [readings372]

end Talmud.UnequalBasketsAndTheDisputedNumeral
