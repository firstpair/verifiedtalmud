import VerifiedTalmud.Catalog
/-! 1:7:3–4. For the lender assume the records were torn up. Examination and complete repentance remain jointly necessary in this account. Group the listed animal contests. Breaking the betting apparatus replaces tearing the documents, with the same two further conditions. -/
namespace Talmud.RestoringWitnessesAfterLendingAndBetting
open Catalog

def paragraph3 : List String := ["מַלְוֶה", "בָרִיבִּית.", "זֶה", "שֶׁהוּא", "מַלְוֶה", "בָרִיבִּית.", "מֵאֵימָתַי", "מְקַבְּלִין", "אוֹתָם.", "מִשֶּׁיִּקְרַע", "אֶת", "שְׁטָרוֹתָיו", "וְיִבָּדֵק", "וְיַחֲזוֹר", "חֲזָרָה", "גְמוּרָה."]
def paragraph4 : List String := ["מַפְרִיחֵי", "יוֹנִים.", "זֶה", "שֶׁהוּא", "מַמְרֶה", "יוֹנִים.", "אֶחָד", "מַמְרֶה", "יוֹנִים", "וְאֶחָד", "מַמְרֶה", "שְׁאָר", "בְּהֵמָה", "חַיָּה", "וָעוֹף.", "מֵאֵימָתַי", "מְקַבְּלִין", "אוֹתוֹ.", "מִשֶּׁיִּשְׁבּוֹר", "אֶת", "פְּגִימָיו", "וְיִבָּדֵק", "וְיַחְזוֹר", "בּוֹ", "חֲזָרָה", "גְמוּרָה."]

def words : List String := paragraph3 ++ paragraph4
def restored (lender torn broken checked repented : Bool) :=
  (if lender then torn else broken) && checked && repented

theorem textualCase (b c r : Bool) :
    ((words.drop 0).take 2 = ["מַלְוֶה", "בָרִיבִּית."] ∧
     (words.drop 9).take 7 = ["מִשֶּׁיִּקְרַע", "אֶת", "שְׁטָרוֹתָיו", "וְיִבָּדֵק", "וְיַחֲזוֹר", "חֲזָרָה", "גְמוּרָה."]) ∧
    (restored true true b c r = true ↔ c = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> cases r <;> decide

theorem consequence (t b c r : Bool) :
    ((words.drop 22).take 9 = ["אֶחָד", "מַמְרֶה", "יוֹנִים", "וְאֶחָד", "מַמְרֶה", "שְׁאָר", "בְּהֵמָה", "חַיָּה", "וָעוֹף."] ∧
     (words.drop 34).take 8 = ["מִשֶּׁיִּשְׁבּוֹר", "אֶת", "פְּגִימָיו", "וְיִבָּדֵק", "וְיַחְזוֹר", "בּוֹ", "חֲזָרָה", "גְמוּרָה."]) ∧
    (restored true t b c r ≠ restored false t b c r ↔ t ≠ b ∧ c = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases b <;> cases c <;> cases r <;> decide

end Talmud.RestoringWitnessesAfterLendingAndBetting
