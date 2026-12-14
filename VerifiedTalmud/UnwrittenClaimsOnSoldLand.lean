import VerifiedTalmud.Catalog
/-! 50b:11–12. A true flag marks a claim that is written in a document. Maintenance of the wife and daughters counts as written, yet the Mishna denies collection. The flag is the Mishna’s ruling. -/
namespace Talmud.UnwrittenClaimsOnSoldLand
open Catalog

def paragraph11 : List String := ["אין", "מוציאין", "לאכילת", "פירות:", "מאי", "טעמא", "אמר", "עולא", "אמר", "ריש", "לקיש", "לפי", "שאין", "כתובין"]
def paragraph12 : List String := ["אמר", "ליה", "רבי", "אבא", "לעולא", "והא", "מזון", "האשה", "והבנות", "דכמאן", "דכתיבי", "דמו", "וקתני", "אין", "מוציאין"]

def words : List String := paragraph11 ++ paragraph12
abbrev collects (written : Bool) := written

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 7).take 1 = ["עולא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 9).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-abba» then decide ((words.drop 16).take 2 = ["רבי", "אבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 11).take 3 = ["לפי", "שאין", "כתובין"]) ∧
    (collects w = false ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (m : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 19).take 10 = ["והא", "מזון", "האשה", "והבנות", "דכמאן", "דכתיבי", "דמו", "וקתני", "אין", "מוציאין"]) ∧
    (collects true = true ∧ (m = false → collects true ≠ m)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.UnwrittenClaimsOnSoldLand
