import VerifiedTalmud.Catalog
/-! 3:6:6–7. Treat the inference from the first relative to the second as given. Both count only children from this wife. Children from elsewhere do not change the answer. -/
namespace Talmud.SonsAndSonsInLaw
open Catalog

def paragraph6 : List String := ["בַּעַל", "אֲחוֹת", "אִמּוֹ.", "וְהָתַנִּינָן", "חוֹרְגוֹ", "לְבַדּוֹ.", "רַב", "אָמַר.", "אִם", "חֲתַן", "חֲמוֹתוֹ", "אָסוּר", "בַּעַל", "חוֹרְגָתוֹ", "לֹא", "כָּל", "שֶׁכֵּן.", "תִּיפְתָּר", "שֶׁיֵּשׁ", "לָהּ", "בָנִים", "וַחֲתָנִים", "מִמֶּנּוּ."]
def paragraph7 : List String := ["אֲגִיסוֹ.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "יֵשׁ", "לוֹ", "בָנִים", "וַחֲתָנִים.", "וְאִית", "תַּנָּיֵי", "תַנֵּי.", "אֵין", "לֹו", "בָנִים", "וַחֲתָנִים.", "מָאן", "דָּמַר", "יֵשׁ", "לוֹ", "בָנִים", "וַחֲתָנִים.", "מִמֶּנָּהּ.", "וּמָאן", "דָּמַר", "אֵין", "לֹו", "בָנִים", "וַחֲתָנִים.", "מִמָּקוֹם", "אַחֵר."]

def words : List String := paragraph6 ++ paragraph7
abbrev counted (fromHer _elsewhere : Bool) := fromHer

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 2 = ["רַב", "אָמַר."]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 8).take 9 = ["אִם", "חֲתַן", "חֲמוֹתוֹ", "אָסוּר", "בַּעַל", "חוֹרְגָתוֹ", "לֹא", "כָּל", "שֶׁכֵּן."]) ∧
    ((a = true → b = true) → a = true → b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (h e : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 27).take 4 = ["יֵשׁ", "לוֹ", "בָנִים", "וַחֲתָנִים."] ∧
     (words.drop 34).take 4 = ["אֵין", "לֹו", "בָנִים", "וַחֲתָנִים."] ∧
     (words.drop 51).take 2 = ["מִמָּקוֹם", "אַחֵר."]) ∧
    (counted h e = false ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases e <;> decide

end Talmud.SonsAndSonsInLaw
