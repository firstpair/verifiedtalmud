import VerifiedTalmud.Catalog
/-! 7:2:3. Let possible spoilage bar consumption and certain spoilage suffice for disposal. The state in which neither action is available is precisely uncertainty, with spoilage possible but unconfirmed. When certainty implies possibility, the two tests never authorize both actions at once. Conversely, a state allowing both would violate that implication. -/
namespace Talmud.YoseAndTheTwoStagesOfDisposal
open Catalog

def words : List String := ["רִבִּי", "לָעְזָר", "בְשֵׁם", "רִבִּי", "הוֹשַׁעְיָה.", "הִסִּיעַ", "דַּעַת", "טָעוֹן", "צוּרָה.", "אָמַר", "רַב", "הוֹשַׁעְיָה.", "מַתְנִיתָה", "אָמְרָה", "כֵן.", "תְּעוּבַּר", "צוּרָתוֹ", "וְיֵצֵא", "לְבֵית", "הַשְּרֵפָה.", "אָמַר", "רִבִּי", "יוֹסֵי", "וְיֵאוּת.", "לְאוֹכְלוֹ", "אֵין", "אַתְּ", "יָכוֹל", "שֶׁמָּא", "נִתְקַלקְלָה", "צוּרָתוֹ.", "לְפוּם", "כֵן", "צָרַךְ", "מֵימַר.", "תְּעוּבַּר", "צוּרָתוֹ", "וְיֵצֵא", "לְבֵית", "הַשְּרֵפָה."]

def actions (possible certain : Bool) := (!possible,certain)

theorem textualCase (p c : Bool) :
    ((words.drop 24).take 7 = ["לְאוֹכְלוֹ", "אֵין", "אַתְּ", "יָכוֹל", "שֶׁמָּא", "נִתְקַלקְלָה", "צוּרָתוֹ."] ∧
     (words.drop 15).take 5 = ["תְּעוּבַּר", "צוּרָתוֹ", "וְיֵצֵא", "לְבֵית", "הַשְּרֵפָה."]) ∧
    (actions p c = (false,false) ↔ p = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

theorem consequence (p c : Bool) :
    ((words.drop 15).take 5 = ["תְּעוּבַּר", "צוּרָתוֹ", "וְיֵצֵא", "לְבֵית", "הַשְּרֵפָה."] ∧
     (words.drop 31).take 4 = ["לְפוּם", "כֵן", "צָרַךְ", "מֵימַר."]) ∧
    (actions p c ≠ (true,true) ↔ (c = true → p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.YoseAndTheTwoStagesOfDisposal
