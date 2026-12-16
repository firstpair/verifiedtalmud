import VerifiedTalmud.Catalog
/-! 7:11:3. Record mother-first and father-first separately. The reverence verse answers the warning question and reverses the order of the next citation. The closing general citation supplies the extirpation argument. Track its wording without inferring how sanctions interact. -/
namespace Talmud.ThreeDistinctProofTextsForCursingParents
open Catalog

def words : List String := ["אַזְהָרָה", "לַמְקַלֵּל", "אָבִיו", "וְאִמּוֹ", "מְנַיִין.", "אִישׁ", "אִמּוֹ", "וְאָבִיו", "תִּירָאוּ.", "עוֹנֶשׁ", "וְכָרֵת", "מְנַיִין.", "וּמְקַלֵּל", "אָבִיו", "וְאִמּוֹ", "מוֹת", "יוּמָת.", "וְאוֹמֵר", "כִּי", "כָּל", "אֲשֶׁר", "יַעֲשֶׂה", "מִכֹּל", "הַתּוֹעֵבוֹת", "הָאֵלֶּה", "וְנִכְרְתוּ."]

inductive Query1172 where
  | warning | penalty | excision
  deriving DecidableEq
open Query1172
def order1172 : Query1172 → Bool × Bool
  | warning => (true,false)
  | penalty => (false,true)
  | excision => (false,false)

theorem textualCase (q : Query1172) :
    ((words.drop 0).take 9 = ["אַזְהָרָה", "לַמְקַלֵּל", "אָבִיו", "וְאִמּוֹ", "מְנַיִין.", "אִישׁ", "אִמּוֹ", "וְאָבִיו", "תִּירָאוּ."] ∧
     (words.drop 9).take 8 = ["עוֹנֶשׁ", "וְכָרֵת", "מְנַיִין.", "וּמְקַלֵּל", "אָבִיו", "וְאִמּוֹ", "מוֹת", "יוּמָת."]) ∧
    ((order1172 q).1 = true ↔ q = warning) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (q : Query1172) :
    ((words.drop 9).take 17 = ["עוֹנֶשׁ", "וְכָרֵת", "מְנַיִין.", "וּמְקַלֵּל", "אָבִיו", "וְאִמּוֹ", "מוֹת", "יוּמָת.", "וְאוֹמֵר", "כִּי", "כָּל", "אֲשֶׁר", "יַעֲשֶׂה", "מִכֹּל", "הַתּוֹעֵבוֹת", "הָאֵלֶּה", "וְנִכְרְתוּ."]) ∧
    (order1172 q = (false,false) ↔ q = excision) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.ThreeDistinctProofTextsForCursingParents
