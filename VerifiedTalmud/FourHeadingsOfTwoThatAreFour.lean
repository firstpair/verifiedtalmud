import VerifiedTalmud.Catalog
/-! 1:1:1. Keep the four subject areas distinct and count categories within each. Count heading-specific slots without assuming the underlying acts are mutually exclusive. -/
namespace Talmud.FourHeadingsOfTwoThatAreFour
open Catalog

def words : List String := ["משנה:", "שְׁבוּעוֹת", "שְׁתַּיִם", "שֶׁהֵן", "אַרְבַּע.", "יְדִיעוֹת", "הַטֻּמְאָה", "שְׁתַּיִם", "שֶׁהֵן", "אַרְבַּע.", "יְצִיאוֹת", "הַשַּׁבָּת", "שְׁתַּיִם", "שֶׁהֵן", "אַרְבַּע.", "מַרְאוֹת", "נְגָעִים", "שְׁנַיִם", "שֶׁהֵם", "אַרְבָּעָה:"]

inductive Heading1203 where
  | oaths | awareness | sabbath | appearances
  deriving DecidableEq
open Heading1203
abbrev counts1203 : Heading1203 → Nat × Nat
  | oaths | awareness | sabbath | appearances => (2,4)

theorem textualCase (h : Heading1203) :
    ((words.drop 1).take 19 = ["שְׁבוּעוֹת", "שְׁתַּיִם", "שֶׁהֵן", "אַרְבַּע.", "יְדִיעוֹת", "הַטֻּמְאָה", "שְׁתַּיִם", "שֶׁהֵן", "אַרְבַּע.", "יְצִיאוֹת", "הַשַּׁבָּת", "שְׁתַּיִם", "שֶׁהֵן", "אַרְבַּע.", "מַרְאוֹת", "נְגָעִים", "שְׁנַיִם", "שֶׁהֵם", "אַרְבָּעָה:"]) ∧
    ((counts1203 h).2 = 2 * (counts1203 h).1) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    ((words.drop 1).take 19 = ["שְׁבוּעוֹת", "שְׁתַּיִם", "שֶׁהֵן", "אַרְבַּע.", "יְדִיעוֹת", "הַטֻּמְאָה", "שְׁתַּיִם", "שֶׁהֵן", "אַרְבַּע.", "יְצִיאוֹת", "הַשַּׁבָּת", "שְׁתַּיִם", "שֶׁהֵן", "אַרְבַּע.", "מַרְאוֹת", "נְגָעִים", "שְׁנַיִם", "שֶׁהֵם", "אַרְבָּעָה:"]) ∧
    (([oaths,awareness,sabbath,appearances].map (fun h => (counts1203 h).2 - (counts1203 h).1)).sum = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourHeadingsOfTwoThatAreFour
