import VerifiedTalmud.Catalog
/-! 15b:14. A flag is true when that sage holds that the loaves went side by side. The paragraph does not say which sage held which view. Both assignments satisfy the wording. Each view then defines the inner loaf differently. -/
namespace Talmud.ThanksgivingLoavesArrangement
open Catalog

def words : List String := ["כיצד", "מהלכות", "רבי", "חייא", "ורבי", "שמעון", "ברבי", "חד", "אמר", "זו", "כנגד", "זו", "וחד", "אמר", "זו", "אחר", "זו", "מאן", "דאמר", "זו", "כנגד", "זו", "הפנימית", "הך", "דמקרבא", "לחומה", "מאן", "דאמר", "זו", "אחר", "זו", "הפנימית", "הך", "דמקרבא", "לב\"ד"]

abbrev fits (a b : Bool) := a != b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 3).take 1 = ["חייא"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 5).take 2 = ["שמעון", "ברבי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 7).take 10 = ["חד", "אמר", "זו", "כנגד", "זו", "וחד", "אמר", "זו", "אחר", "זו"]) ∧
    (fits a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 26).take 8 = ["מאן", "דאמר", "זו", "אחר", "זו", "הפנימית", "הך", "דמקרבא"]) ∧
    (fits a b = true → fits b a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ThanksgivingLoavesArrangement
