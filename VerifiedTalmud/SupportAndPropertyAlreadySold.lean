import VerifiedTalmud.Catalog
/-! 50b:13. Ulla limits the enacted written status of support for wife and daughters to unencumbered assets. Compare with a claim actually written for both asset classes. Test this condition alone. Reish Lakish’s explanation can retain its force once written status is indexed by the property against which collection is sought. A single flag cannot represent both values for support. -/
namespace Talmud.SupportAndPropertyAlreadySold
open Catalog

def words : List String := ["א\"ל", "התם", "מעיקרא", "הכי", "אתקון", "כתובין", "הן", "אצל", "בני", "חורין", "ואין", "כתובין", "הן", "אצל", "משועבדין"]

def context50bp12 : List String := ["אמר", "ליה", "רבי", "אבא", "לעולא", "והא", "מזון", "האשה", "והבנות", "דכמאן", "דכתיבי", "דמו", "וקתני", "אין", "מוציאין"]
def context50bp11 : List String := ["אין", "מוציאין", "לאכילת", "פירות:", "מאי", "טעמא", "אמר", "עולא", "אמר", "ריש", "לקיש", "לפי", "שאין", "כתובין"]
def treatedAsWritten (support purchasers : Bool) := !support || !purchasers
def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((context50bp12.drop 2).take 2 = ["רבי", "אבא"]) else
  if p = «ulla» then decide ((context50bp12.drop 4).take 1 = ["לעולא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context50bp11.drop 9).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (buyers : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 1).take 4 = ["התם", "מעיקרא", "הכי", "אתקון"] ∧
     (words.drop 5).take 5 = ["כתובין", "הן", "אצל", "בני", "חורין"]) ∧
    (((context50bp12.drop 6).take 6 = ["מזון", "האשה", "והבנות", "דכמאן", "דכתיבי", "דמו"]) ∧ (treatedAsWritten true buyers ≠ treatedAsWritten false buyers ↔ buyers = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases buyers <;> decide

theorem consequence (flag : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 5).take 10 = ["כתובין", "הן", "אצל", "בני", "חורין", "ואין", "כתובין", "הן", "אצל", "משועבדין"]) ∧
    (((context50bp12.drop 6).take 6 = ["מזון", "האשה", "והבנות", "דכמאן", "דכתיבי", "דמו"]) ∧ (¬ (flag = treatedAsWritten true false ∧ flag = treatedAsWritten true true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases flag <;> decide

end Talmud.SupportAndPropertyAlreadySold
