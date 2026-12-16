import VerifiedTalmud.Catalog
/-! 3:5:1. Use the stated pre-festival intervals as minimum numbers of days since burial. The mourning periods have distinct cutoffs. Reaching eight days always includes the three-day threshold. -/
namespace Talmud.SevenAndThirtyBeforeAFestival
open Catalog

def words : List String := ["משנה:", "הַקּוֹבֵר", "אֶת", "מֵתוֹ", "שְׁלֹשֶׁת", "יָמִים", "קוֹדֶם", "לָרֶגֶל", "בָּטְלוּ", "מִמֶּנּוּ", "גְּזֵירַת", "שִׁבְעָה.", "שְׁמוֹנַת", "יָמִים", "קוֹדֶם", "לָרֶגֶל", "בָּטְלוּ", "מִמֶּנּוּ", "גְּזֵירַת", "שְׁלֹשִׁים", "מִפְּנֵי", "שֶׁאָמְרוּ", "שַׁבָּת", "עוֹלָה", "וְאֵינָהּ", "מַפְסֶקֶת", "רְגָלִים", "מַפְסִיקִין", "וְאֵינָן", "עוֹלִין:"]

abbrev seven398 (n : Nat) := 3 ≤ n
abbrev thirty398 (n : Nat) := 8 ≤ n

theorem textualCase (n : Nat) :
    ((words.drop 4).take 8 = ["שְׁלֹשֶׁת", "יָמִים", "קוֹדֶם", "לָרֶגֶל", "בָּטְלוּ", "מִמֶּנּוּ", "גְּזֵירַת", "שִׁבְעָה."]) ∧
    (seven398 n ∧ ¬ thirty398 n ↔ 3 ≤ n ∧ n ≤ 7) := by
  refine ⟨by decide, ?_⟩
  unfold seven398 thirty398
  omega

theorem consequence (n : Nat) :
    ((words.drop 12).take 8 = ["שְׁמוֹנַת", "יָמִים", "קוֹדֶם", "לָרֶגֶל", "בָּטְלוּ", "מִמֶּנּוּ", "גְּזֵירַת", "שְׁלֹשִׁים"]) ∧
    (thirty398 n → seven398 n) := by
  refine ⟨by decide, ?_⟩
  unfold thirty398 seven398
  omega

end Talmud.SevenAndThirtyBeforeAFestival
