import VerifiedTalmud.Catalog
/-! 8:2:1. Track the two independent injuries of the first clause and hold the cut in the second clause fixed. Treat the thread as meeting the stated minimum. The two indicators refer to the paired organs in the opening clause. This is a reading of the legal categories in the text. -/
namespace Talmud.TheThreadAndTheIndependentCondition
open Catalog

def words : List String := ["משנה:", "אֵי", "זֶהוּ", "פְּצוּעַ", "דַכָּא.", "כָּל", "שֶׁנִּפְצְעוּ", "הַבֵּצִים", "שֶׁלּוֹ", "וַאֲפִילוּ", "אַחַת", "מֵהֶן.", "וּכְרוּת", "שָׁפְכָה", "כַּל", "שֶׁיִּכָּרֵת", "הַגִיד", "וְנִשְׁתַּיֵיר", "בָּעֲטָרָה", "אֲפִילוּ", "כְּחוּט", "כָּשֵׁר.", "פְּצוּעַ", "דַכָּא", "וּכְרוּת", "שָׁפְכָה", "מוּתָּרִין", "בַּגִּיּוֹרֶת", "וּבַמְשׁוּחְרֶרֶת", "וְאֵינָן", "אֲסוּרִין", "אֶלָּא", "מִלָּבוֹא", "בַקָּהָל", "שֶׁנֶּאֱמַר", "לֹא", "יָבוֹא", "פְּצוּעַ", "דַכָּא", "וּכְרוּת", "שָׁפְכָה", "בִּקְהַל", "יי."]

abbrev restricted1850 (one other cut thread : Bool) := one || other || (cut && !thread)

theorem textualCase (a b : Bool) :
    ((words.drop 5).take 7 = ["כָּל", "שֶׁנִּפְצְעוּ", "הַבֵּצִים", "שֶׁלּוֹ", "וַאֲפִילוּ", "אַחַת", "מֵהֶן."] ∧
     (words.drop 17).take 5 = ["וְנִשְׁתַּיֵיר", "בָּעֲטָרָה", "אֲפִילוּ", "כְּחוּט", "כָּשֵׁר."]) ∧
    (restricted1850 a b true false ≠ restricted1850 a b true true ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b c t : Bool) :
    ((words.drop 9).take 3 = ["וַאֲפִילוּ", "אַחַת", "מֵהֶן."] ∧
     (words.drop 14).take 8 = ["כַּל", "שֶׁיִּכָּרֵת", "הַגִיד", "וְנִשְׁתַּיֵיר", "בָּעֲטָרָה", "אֲפִילוּ", "כְּחוּט", "כָּשֵׁר."]) ∧
    (restricted1850 a b c t = restricted1850 b a c t) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases t <;> decide

end Talmud.TheThreadAndTheIndependentCondition
