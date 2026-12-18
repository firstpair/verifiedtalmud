import VerifiedTalmud.Catalog
/-! 7:7:5. Identify the three quotations by their references in Leviticus. The first two concern the prohibition and excision. Compare chapter and verse together for the three initial citations. Leave the concluding verbal analogies separate. -/
namespace Talmud.ThreeQuestionsAndTheirProofTexts
open Catalog

def words : List String := ["אַזְהָרָה", "לָאִשָּׁה", "הַמֵּבִיאָה", "אֶת", "הַבְּהֵמָה", "עָלֶיהָ", "מְנַיִין.", "וְאִשָּׁה", "לֹא", "תַעֲמֹד", "לִפְנֵי", "בְהֵמָה", "לְרִבְעָהּ", "תֶּבֶל", "הוּא.", "כָּרֵת", "מְנַיִין.", "כִּי", "כָּל", "אֲשֶׁר", "יַעֲשֶׂה", "מִכֹּל", "הַתּוֹעֵבוֹת", "הָאֵלֶּה", "וְנִכְרְתוּ.", "עוֹנֶשׁ", "מְנַיִין.", "וְאִשָּׁה", "אֲשֶׁר", "תַּעֲמֹד", "לִפְנֵי", "בְהֵֵמָה", "לְרִבְעָה", "אוֹתָהּ", "וְהָרַגְתָּ", "אֶת", "הָאִשָּׁה", "וְאֶת", "הַבְּהֵמָה", "מוֹת", "יוּמָתוּ", "דְּמֵיהֶם", "בָּם.", "אַתְּ", "יְלִיף", "הֲרִיגָה", "מֵהֲרִיגָה.", "סְקִילָה", "מִסְּקִילָה.", "דְּמֵיהֶם", "בָּם", "מִדְּמֵיהֶם", "בָּם."]

inductive Issue1809 where | warning | excision | sentence deriving DecidableEq
abbrev verse1809 : Issue1809 → Nat × Nat | .warning => (18,23) | .excision => (18,29) | .sentence => (20,16)

theorem textualCase (q : Issue1809) :
    ((words.drop 0).take 2 = ["אַזְהָרָה", "לָאִשָּׁה"] ∧
     (words.drop 15).take 2 = ["כָּרֵת", "מְנַיִין."] ∧
     (words.drop 25).take 2 = ["עוֹנֶשׁ", "מְנַיִין."]) ∧
    ((verse1809 q).1 = 18 ↔ q = .warning ∨ q = .excision) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (a b : Issue1809) :
    ((words.drop 7).take 3 = ["וְאִשָּׁה", "לֹא", "תַעֲמֹד"] ∧
     (words.drop 17).take 4 = ["כִּי", "כָּל", "אֲשֶׁר", "יַעֲשֶׂה"] ∧
     (words.drop 27).take 3 = ["וְאִשָּׁה", "אֲשֶׁר", "תַּעֲמֹד"]) ∧
    (verse1809 a = verse1809 b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ThreeQuestionsAndTheirProofTexts
