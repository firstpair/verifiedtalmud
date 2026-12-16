import VerifiedTalmud.Catalog
/-! 1:7:11. Count only themes in the supplied Hebrew paragraph. The English adds an honor comparison in brackets. Pairing does not by itself establish identical penalties. Even with the three partners recognized, the text expressly excludes the physical comparison. Use striking as a witness to the limit. -/
namespace Talmud.TheLimitOfTheParentalAnalogy
open Catalog

def words : List String := ["אִישׁ", "אִמּוֹ", "וְאָבִיו", "תִּירָאוֹ", "וְנֶאֱמַר", "אֶת", "יי", "אֱלֹהֶיךָ", "תִירָא.", "הִקִּישׁ", "מוֹרָא", "אָב", "וָאֵם", "לְמוֹרָא", "הַמָּקוֹם.", "נֶאֱמַר", "וּמְקַלֵּל", "אָבִיו", "וְאִמּוֹ", "מוֹת", "יוּמָת.", "וְנֶאֱמַר", "אִישׁ", "אִישׁ", "כִּי", "יְקַלֵּל", "אֱלֹהָיו", "וְנָשָׂא", "חֵטְאוֹ.", "הִקִּישׁ", "קִילְלַת", "אָב", "וָאֵם", "לְקִילְלַת", "הַמָּקוֹם.", "אֲבָל", "אֵי", "אֶיפְשָׁר", "לוֹמַר", "מַכֶּה", "כְּלַפֵּי", "לְמַעֲלָה.", "וְכֵן", "בְּדִין", "מִפְּנֵי", "שֶׁשְּׁלָשְׁתָּן", "שׁוּתָפִין", "בּוֹ."]

inductive Topic1081 where
  | reverence | cursing | striking
  deriving DecidableEq
open Topic1081
def paired1081 : Topic1081 → Bool
  | reverence | cursing => true
  | striking => false

theorem textualCase (t : Topic1081) :
    ((words.drop 9).take 6 = ["הִקִּישׁ", "מוֹרָא", "אָב", "וָאֵם", "לְמוֹרָא", "הַמָּקוֹם."] ∧
     (words.drop 29).take 6 = ["הִקִּישׁ", "קִילְלַת", "אָב", "וָאֵם", "לְקִילְלַת", "הַמָּקוֹם."]) ∧
    (paired1081 t = true ↔ t = reverence ∨ t = cursing) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    ((words.drop 35).take 13 = ["אֲבָל", "אֵי", "אֶיפְשָׁר", "לוֹמַר", "מַכֶּה", "כְּלַפֵּי", "לְמַעֲלָה.", "וְכֵן", "בְּדִין", "מִפְּנֵי", "שֶׁשְּׁלָשְׁתָּן", "שׁוּתָפִין", "בּוֹ."]) ∧
    (¬ (∀ t, paired1081 t = true)) := by
  refine ⟨by decide, ?_⟩
  intro h; have bad := h striking; cases bad

end Talmud.TheLimitOfTheParentalAnalogy
