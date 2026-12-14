import VerifiedTalmud.Catalog
/-! 65b:1–2. The first flag says the offering is communal. Rabbi Tavi in the name of Rabbi Yoshiya reads the verse of the New Moon offering as requiring the new contribution for every communal offering. The second flag records the decree: the bull is treated like the goat. Without that decree the bull would not be bound by the rule. -/
namespace Talmud.NewFundForCommunalOfferings
open Catalog

def paragraph1 : List String := ["קרבנות", "צבור", "קא", "אמרת", "שאני", "קרבנות", "צבור", "כדרבי", "טבי", "אמר", "רבי", "יאשיה", "דאמר", "רבי", "טבי", "אמר", "רבי", "יאשיה", "אמר", "קרא", "(במדבר", "כח,", "יד)", "זאת", "עולת", "חדש", "בחדשו", "אמרה", "תורה", "חדש", "והבא", "לי", "קרבן", "מתרומה", "חדשה"]
def paragraph2 : List String := ["הא", "תינח", "שעיר", "פר", "מאי", "איכא", "למימר", "גזירה", "פר", "אטו", "שעיר"]

def words : List String := paragraph1 ++ paragraph2
abbrev fromNewFund (communal decreedWithGoat : Bool) : Bool := communal || decreedWithGoat

def inPassage (p : Person) : Bool :=
  if p = «rebbi-tebi» then decide ((words.drop 13).take 5 = ["רבי", "טבי", "אמר", "רבי", "יאשיה"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 15).take 4 = ["אמר", "רבי", "יאשיה", "אמר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rebbi-tebi» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 27).take 8 = ["אמרה", "תורה", "חדש", "והבא", "לי", "קרבן", "מתרומה", "חדשה"]) ∧
    (fromNewFund true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rebbi-tebi» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 42).take 4 = ["גזירה", "פר", "אטו", "שעיר"]) ∧
    (fromNewFund false true = true ∧ fromNewFund false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NewFundForCommunalOfferings
