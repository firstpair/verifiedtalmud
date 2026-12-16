import VerifiedTalmud.Catalog
/-! 5:5:3. The three cases distinguish misidentifying the food, misjudging permission and acting with knowledge. Only the second combines knowledge of status with error. The argument excludes a profane-object reading for the priest. Among the two mistakes only the permission error survives that exclusion. The result concerns the analogy, not an independent award of damages. -/
namespace Talmud.TwoKindsOfMistakeAboutHeave
open Catalog

def words : List String := ["עַד", "כְּדוֹן", "כְּסָבוּר", "שֶׁהוּא", "חוּלִין.", "הָיָה", "יוֹדֵעַ", "בָּהּ", "שֶׁהִיא", "תְרוּמָה", "וּכְסָבוּר", "שֶׁמּוּתָּר", "לְטַמּוֹתָהּ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "הַכֹּהֲנִים", "שֶׁפִּיגְּלוּ", "בַּמִּקְדָּשׁ", "מְזִידִין", "חַיָיבִין.", "מָה", "אֲנָן", "קַיָימִין.", "אִם", "כְּסָבוּר", "כֹּהֵן", "שֶׁהוּא", "חוּלִין.", "וְיֵשׁ", "פִּיגּוּל", "בְּחוּלִין.", "אֶלָּא", "כֵן", "אֲנָן", "קַיָימִין", "בְּיוֹדֵעַ", "בָּהֶן", "שֶׁהֵן", "קוֹדֶשׁ.", "וְסָבוּר", "לוֹמַר", "שֶׁמּוּתָּר", "לְפַגֵּל", "בַּקּוֹדֶשׁ.", "וְהָכָא", "בְּיוֹדֵעַ", "שֶׁהִיא", "תְרוּמָה", "וְסָבוּר", "לוֹמַר", "מוּתָּר", "לְטַמּוֹתָהּ."]

inductive Mistake1055 where
  | wrongStatus | wrongPermission | deliberate
  deriving DecidableEq
open Mistake1055
abbrev knows1055 (m : Mistake1055) := m ≠ wrongStatus
abbrev mistaken1055 (m : Mistake1055) := m ≠ deliberate

theorem textualCase (m : Mistake1055) :
    ((words.drop 2).take 3 = ["כְּסָבוּר", "שֶׁהוּא", "חוּלִין."] ∧
     (words.drop 5).take 8 = ["הָיָה", "יוֹדֵעַ", "בָּהּ", "שֶׁהִיא", "תְרוּמָה", "וּכְסָבוּר", "שֶׁמּוּתָּר", "לְטַמּוֹתָהּ."]) ∧
    (knows1055 m ∧ mistaken1055 m ↔ m = wrongPermission) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    ((words.drop 29).take 3 = ["וְיֵשׁ", "פִּיגּוּל", "בְּחוּלִין."] ∧
     (words.drop 36).take 4 = ["בְּיוֹדֵעַ", "בָּהֶן", "שֶׁהֵן", "קוֹדֶשׁ."] ∧
     (words.drop 45).take 8 = ["וְהָכָא", "בְּיוֹדֵעַ", "שֶׁהִיא", "תְרוּמָה", "וְסָבוּר", "לוֹמַר", "מוּתָּר", "לְטַמּוֹתָהּ."]) ∧
    (mistaken1055 wrongStatus ∧ ¬ knows1055 wrongStatus ∧ knows1055 wrongPermission ∧ mistaken1055 wrongPermission) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoKindsOfMistakeAboutHeave
