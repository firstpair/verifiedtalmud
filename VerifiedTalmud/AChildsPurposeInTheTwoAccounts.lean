import VerifiedTalmud.Catalog
/-! 16:7:3. The texts address the same age category while giving opposite responses. A rule assigning a single reaction across that category cannot reproduce both. This describes the textual contrast alone. In the reply the child sees a need in one setting and has no use for the grass. Reversing those facts reverses the explanation. The account is a historical Sabbath discussion. -/
namespace Talmud.AChildsPurposeInTheTwoAccounts
open Catalog

def words : List String := ["אֲבָל", "קָטָן", "שֶׁבָּא", "לְכַבּוֹת", "אֵין", "שׁוֹמְעִין", "לוֹ.", "וְלֹא", "כֵן", "תַּנֵּי.", "רָאוּ", "אוֹתוֹ", "יוֹצֵא", "וּמְלַקֵּט", "עֲשָׂבִים", "אֵין", "אַתְּ", "זָקוּק", "לוֹ.", "תַּמָּן", "אֵין", "לוֹ", "צוֹרֶךְ", "בָּעֲשָׂבִים.", "בְּרַם", "הָכָא", "יֵשׁ", "לוֹ", "צוֹרֶךְ", "כִּיבּוּי."]

def distinguishes (needsGrass seesNeed : Bool) := !needsGrass && seesNeed
def sameAgeRule (uniform : Bool) := (uniform, uniform)

theorem textualCase (uniform : Bool) :
    ((words.drop 0).take 7 = ["אֲבָל", "קָטָן", "שֶׁבָּא", "לְכַבּוֹת", "אֵין", "שׁוֹמְעִין", "לוֹ."] ∧
     (words.drop 10).take 9 = ["רָאוּ", "אוֹתוֹ", "יוֹצֵא", "וּמְלַקֵּט", "עֲשָׂבִים", "אֵין", "אַתְּ", "זָקוּק", "לוֹ."]) ∧
    (sameAgeRule uniform ≠ (false,true) ∧ sameAgeRule uniform ≠ (true,false)) := by
  refine ⟨by decide, ?_⟩
  cases uniform <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 19).take 5 = ["תַּמָּן", "אֵין", "לוֹ", "צוֹרֶךְ", "בָּעֲשָׂבִים."] ∧
     (words.drop 24).take 6 = ["בְּרַם", "הָכָא", "יֵשׁ", "לוֹ", "צוֹרֶךְ", "כִּיבּוּי."]) ∧
    ((distinguishes a b || distinguishes b a) = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AChildsPurposeInTheTwoAccounts
