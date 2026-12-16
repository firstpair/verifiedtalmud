import VerifiedTalmud.Catalog
/-! 4:4:4. Extract the three samples with their written conjunctions and punctuation. This tests the explicit wording proposed in response to the question. Within the quoted examples alone, the expanded wording identifies the Second Tithe case. No universal minimum word count is implied. -/
namespace Talmud.NamingTheTransactionExplicitly
open Catalog

def words : List String := ["מַהוּ", "צָרִיךְ", "לְפָרֵשׁ", "זֶה", "גִּיטֵּיךְ", "וְזֶה", "קִידּוּשָׁךְ", "וְהָכָא", "זֶה", "פִידְיוֹן", "מַעֵשֵׂר", "שֵׁינִי."]

inductive Act1103 where
  | divorce | betrothal | redemption
  deriving DecidableEq
open Act1103
def formula1103 : Act1103 → List String
  | divorce => (words.drop 3).take 2
  | betrothal => (words.drop 5).take 2
  | redemption => words.drop 8

theorem textualCase (a b : Act1103) :
    ((words.drop 0).take 12 = ["מַהוּ", "צָרִיךְ", "לְפָרֵשׁ", "זֶה", "גִּיטֵּיךְ", "וְזֶה", "קִידּוּשָׁךְ", "וְהָכָא", "זֶה", "פִידְיוֹן", "מַעֵשֵׂר", "שֵׁינִי."]) ∧
    (formula1103 a = formula1103 b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Act1103) :
    ((words.drop 7).take 5 = ["וְהָכָא", "זֶה", "פִידְיוֹן", "מַעֵשֵׂר", "שֵׁינִי."]) ∧
    ((formula1103 a).length = 4 ↔ a = redemption) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NamingTheTransactionExplicitly
