import VerifiedTalmud.Catalog
/-! 9:3:6. The window comparison between households becomes a comparison between years at the Sanctuary. The predicates for whitening and reddening recur in the same order. The paragraph ends with the move to the rock and supplies no further color report. -/
namespace Talmud.FromWindowsToTheSanctuaryAndRock
open Catalog

def words : List String := ["בָּרִאשׁוֹנָה", "הָיוּ", "קוֹשְׁרִין", "אוֹתוֹ", "בַחֲלוֹנוֹתֵיהֶם.", "וְיֵשׁ", "מֵהֶן", "שֶׁהָיָה", "מַלְבִּין", "וְיֵשׁ", "מֵהֶם", "שֶׁהָיָה", "מַאֲדִים.", "וְהָיוּ", "מִתָבַּיְישִׁין", "אֵילּוּ", "מֵאֵילּוּ.", "חָזְרוּ", "לִהְיוֹת", "קוֹשְׁרִים", "אוֹתוֹ", "בְפִתָחוֹ", "שֶׁלְהֵיכָל.", "וְיֵשׁ", "שָׁנִים", "שֶׁהָיָה", "מַלְבִּין", "וְיֵשׁ", "שָׁנִים", "שֶׁהָיָה", "מַאֲדִים.", "חָזְרוּ", "וְקָשְׁרוּ", "אוֹתוֹ", "בַסֶּלַע."]

abbrev colors426 (n : Nat) := (words[n]?,words[n+4]?)

theorem textualCase  :
    ((words.drop 5).take 8 = ["וְיֵשׁ", "מֵהֶן", "שֶׁהָיָה", "מַלְבִּין", "וְיֵשׁ", "מֵהֶם", "שֶׁהָיָה", "מַאֲדִים."] ∧
     (words.drop 23).take 8 = ["וְיֵשׁ", "שָׁנִים", "שֶׁהָיָה", "מַלְבִּין", "וְיֵשׁ", "שָׁנִים", "שֶׁהָיָה", "מַאֲדִים."]) ∧
    (colors426 8 = colors426 26 ∧ colors426 8 = (some "מַלְבִּין",some "מַאֲדִים.")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 4 = ["חָזְרוּ", "וְקָשְׁרוּ", "אוֹתוֹ", "בַסֶּלַע."]) ∧
    (words.drop 34 = ["בַסֶּלַע."]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FromWindowsToTheSanctuaryAndRock
