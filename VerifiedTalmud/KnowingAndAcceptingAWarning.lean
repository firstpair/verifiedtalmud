import VerifiedTalmud.Catalog
/-! 5:1:8. Classify the four responses in the opening rule. Test only the response requirement, holding the warning and other conditions fixed. Read the repeated formula identically in both cases. Determine when the responses give opposite results. -/
namespace Talmud.KnowingAndAcceptingAWarning
open Catalog

def words : List String := ["הָיוּ", "מַתְרִין", "בּוֹ", "וְשׁוֹתֵק.", "מַתְרִין", "בּוֹ", "וּמַרְכִין", "בְּרֹאשׁוֹ.", "אַף", "עַל", "פִּי", "שֶׁאוֹמֵר", "יוֹדֵעַ", "אֲנִי.", "פָּטוּר.", "עַד", "שֶׁיֹּאמַר.", "עַל", "מְנָת", "כֵּן", "אֲנִי", "עוֹשֶׂה.", "רָאוּהוּ", "שׁוֹפֵךְ", "דָּם.", "אָ‍מְרוּ", "לוֹ.", "הֲוֵי", "יוֹדֵעַ", "שֶׁבֶּן", "בְּרִית", "הוּא", "וְהַתּוֹרָה", "אָמְרָה", "שׁוֹפֵךְ", "דַּם", "הָאָדָם", "בָּאָדָם", "דָּמוֹ", "יִשָּׁפֵךְ.", "אַף", "עַל", "פִּי", "שֶׁאָמַר.", "יוֹדֵעַ", "אֲנִי.", "פָּטוּר", "עַד", "שֶׁיֹּאמַר.", "עַל", "מְנָת", "כֵּן", "אֲנִי", "עוֹשֶׂה.", "רָאוּהוּ", "מְחַלֵּל", "שַׁבָּת.", "אָמְרוּ", "לוֹ.", "הֲוֵי", "יוֹדֵעַ", "שֶׁהוּא", "שַׁבָּת", "וְהַתּוֹרָה", "אָמְרָה", "מְחַלְלֶיהָ", "מוֹת", "יוּמָת.", "אַף", "עַל", "פִּי", "שֶׁאָמַר.", "יוֹדֵעַ", "אֲנִי.", "פָּטוּר.", "עַד", "שֶׁיֹּאמַר.", "עַל", "מְנָת", "כֵּן", "אֲנִי", "עוֹשֶׂה."]

inductive Reply1808 where | silence | nod | know | accept deriving DecidableEq
abbrev verbal1808 : Reply1808 → Bool | .know | .accept => true | _ => false
abbrev enough1808 : Reply1808 → Bool | .accept => true | _ => false

theorem textualCase (r : Reply1808) :
    ((words.drop 0).take 4 = ["הָיוּ", "מַתְרִין", "בּוֹ", "וְשׁוֹתֵק."] ∧
     (words.drop 4).take 4 = ["מַתְרִין", "בּוֹ", "וּמַרְכִין", "בְּרֹאשׁוֹ."] ∧
     (words.drop 8).take 7 = ["אַף", "עַל", "פִּי", "שֶׁאוֹמֵר", "יוֹדֵעַ", "אֲנִי.", "פָּטוּר."]) ∧
    ((verbal1808 r = true ∧ enough1808 r = false) ↔ r = .know) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Reply1808) :
    ((words.drop 22).take 3 = ["רָאוּהוּ", "שׁוֹפֵךְ", "דָּם."] ∧
     (words.drop 49).take 5 = ["עַל", "מְנָת", "כֵּן", "אֲנִי", "עוֹשֶׂה."] ∧
     (words.drop 54).take 3 = ["רָאוּהוּ", "מְחַלֵּל", "שַׁבָּת."] ∧
     (words.drop 77).take 5 = ["עַל", "מְנָת", "כֵּן", "אֲנִי", "עוֹשֶׂה."]) ∧
    (enough1808 a ≠ enough1808 b ↔ (a = .accept ∧ b ≠ .accept) ∨ (b = .accept ∧ a ≠ .accept)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.KnowingAndAcceptingAWarning
