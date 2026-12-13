import VerifiedTalmud.Catalog
/-! 7:10:9. Tabulate the three contrasts in the passage, in order. A row belongs to one of the two accounts precisely if the first and second observations agree and so do the second and third. In this pair of complementary descriptions, agreement with the positive row in at least two columns and agreement with the negative row in at least two are mutually exclusive and exhaustive. -/
namespace Talmud.ThreeContrastsInTheTwoReports
open Catalog

def words : List String := ["אוֹ", "זֶה", "פִיתוֹם", "הַמְדַבֵּר", "מִשֶּׁיחְיוֹ.", "וְיִדְּעוֹנִי", "זֶה", "הַמְדַבֵּר", "בְּפִיו.", "הֲרֵי", "אֵילּוּ", "בִסְקִילָה", "וְהַנִּשְׁאָל", "בָּהֶן", "בְּאַזְהָרָה.", "וְדוֹרֵשׁ", "אֶל", "הַמֵּתִים.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "זֶה", "הַנִּשְׁאַל", "בַּגּוּלְגּוֹלֶת.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "זֶה", "הַנִּשְׁאַל", "בִּזְכוּרוֹ.", "מַה", "בֵין", "הַנִּשְׁאַל", "בַּגּוּלְגּוֹלֶת", "לַמַּעֲלֶה", "בִזְכוּרוֹ.", "שֶׁהַנִּשְׁאַל", "בַּגּוּלְגּוֹלֶת", "עוֹלֶה", "כְדַרְכּוֹ", "וְעוֹלֶה", "בַשַּׁבָּת", "וְהַהֶדְיוֹט", "מַעֲלֶה", "אֶת", "הַמֶּלֶךְ.", "וְהַמַּעֲלֶה", "בִזְכוּרוֹ", "אֵינוֹ", "עוֹלֶה", "כְדַרְכּוֹ", "וְאֵינוֹ", "עוֹלֶה", "בַשַּׁבָּת", "וְאֵין", "הַהֶדְיוֹט", "מַעֲלֶה", "אֶת", "הַמֶּלֶךְ."]

def signature (skull : Bool) := (skull,skull,skull)
def distance (a b c : Bool) := (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)

theorem textualCase (a b c : Bool) :
    ((words.drop 38).take 4 = ["עוֹלֶה", "כְדַרְכּוֹ", "וְעוֹלֶה", "בַשַּׁבָּת"] ∧
     (words.drop 48).take 6 = ["אֵינוֹ", "עוֹלֶה", "כְדַרְכּוֹ", "וְאֵינוֹ", "עוֹלֶה", "בַשַּׁבָּת"] ∧
     (words.drop 54).take 5 = ["וְאֵין", "הַהֶדְיוֹט", "מַעֲלֶה", "אֶת", "הַמֶּלֶךְ."]) ∧
    (((a,b,c) = signature true ∨ (a,b,c) = signature false) ↔ a = b ∧ b = c) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a b c : Bool) :
    ((words.drop 18).take 3 = ["אִית", "תַּנָּיֵי", "תַנֵּי."] ∧
     (words.drop 42).take 4 = ["וְהַהֶדְיוֹט", "מַעֲלֶה", "אֶת", "הַמֶּלֶךְ."] ∧
     (words.drop 54).take 5 = ["וְאֵין", "הַהֶדְיוֹט", "מַעֲלֶה", "אֶת", "הַמֶּלֶךְ."]) ∧
    (2 ≤ distance a b c ↔ ¬ 2 ≤ distance (!a) (!b) (!c)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.ThreeContrastsInTheTwoReports
