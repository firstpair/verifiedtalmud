import VerifiedTalmud.Catalog
/-! 1:2:1. Each successor is a co-wife in the relationship specified by the Mishnah. Assume the initiating exemption applies and no exception intervenes. The flag records only this source of exemption. Assume the exception is available for the particular relative, respecting the restrictions in the closing sentence. -/
namespace Talmud.ContinuingExemptionAlongACowifeChain
open Catalog

def words : List String := ["משנה:", "הֲרֵי", "אֵילּוּ", "פּוֹטְרוֹת", "צָרוֹתֵיהֶן", "וְצָרוֹת", "צָרוֹתֵיהֶן", "מִן", "הַחֲלִיצָה", "וּמִן", "הַיִיבּוּם", "עַד", "סוֹף", "הָעוֹלָם.", "וְכוּלָּם", "אִם", "מֵתוּ", "אוֹ", "מֵיאֵנוּ", "אוֹ", "נִתְגָּרְשׁוּ", "אוֹ", "שֶׁנִּמְצְאוּ", "אַיילוֹנִיוֹת", "צָרוֹתֵיהֶן", "מוּתָּרוֹת.", "וְאֵי", "אַתְּ", "יָכוֹל", "לוֹמַר", "בַּחֲמוֹתוֹ", "וּבְאֵם", "חֲמוֹתוֹ", "שֶׁנִּמְצְאוּ", "אַיילוֹנִיוֹת", "אוֹ", "שֶׁמֵּיאֵינוּ."]

def exempt1842 (base : Bool) : Nat → Bool | 0 => base | n+1 => exempt1842 base n

theorem textualCase (n : Nat) :
    ((words.drop 3).take 11 = ["פּוֹטְרוֹת", "צָרוֹתֵיהֶן", "וְצָרוֹת", "צָרוֹתֵיהֶן", "מִן", "הַחֲלִיצָה", "וּמִן", "הַיִיבּוּם", "עַד", "סוֹף", "הָעוֹלָם."]) ∧
    (exempt1842 true n = true) := by
  refine ⟨by decide, ?_⟩
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem consequence (n : Nat) :
    ((words.drop 14).take 12 = ["וְכוּלָּם", "אִם", "מֵתוּ", "אוֹ", "מֵיאֵנוּ", "אוֹ", "נִתְגָּרְשׁוּ", "אוֹ", "שֶׁנִּמְצְאוּ", "אַיילוֹנִיוֹת", "צָרוֹתֵיהֶן", "מוּתָּרוֹת."]) ∧
    (exempt1842 false n ≠ exempt1842 true n) := by
  refine ⟨by decide, ?_⟩
  induction n with
  | zero => decide
  | succ n ih => exact ih

end Talmud.ContinuingExemptionAlongACowifeChain
