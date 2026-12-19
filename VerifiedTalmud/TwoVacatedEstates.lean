import VerifiedTalmud.Catalog
/-! 38b:20. The answer at 39a:1 explains that the owners left under compulsion. The second designation corresponds to departure by choice. -/
namespace Talmud.TwoVacatedEstates
open Catalog

def words : List String := ["מאי", "שנא", "הנך", "דקרו", "להו", "נטושים", "ומאי", "שנא", "הני", "דקרו", "להו", "רטושים"]

def context39ap1 : List String := ["נטושים", "דבע\"כ", "דכתיב", "(שמות", "כג,", "יא)", "והשביעית", "תשמטנה", "ונטשתה", "אפקעתא", "דמלכא", "רטושים", "דמדעתן", "דכתיב", "(הושע", "י,", "יד)", "אם", "על", "בנים", "רוטשה"]
inductive Term where
  | netushim | retushim
  deriving DecidableEq
def voluntary : Term → Bool
  | .netushim => false
  | .retushim => true

theorem textualCase  :
    ((words.drop 3).take 3 = ["דקרו", "להו", "נטושים"]) ∧
    ((context39ap1.drop 0).take 13 = ["נטושים", "דבע\"כ", "דכתיב", "(שמות", "כג,", "יא)", "והשביעית", "תשמטנה", "ונטשתה", "אפקעתא", "דמלכא", "רטושים", "דמדעתן"] ∧ (voluntary .netushim = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Term) :
    ((words.drop 9).take 3 = ["דקרו", "להו", "רטושים"]) ∧
    ((context39ap1.drop 0).take 13 = ["נטושים", "דבע\"כ", "דכתיב", "(שמות", "כג,", "יא)", "והשביעית", "תשמטנה", "ונטשתה", "אפקעתא", "דמלכא", "רטושים", "דמדעתן"] ∧ (voluntary x = true ↔ x = .retushim)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.TwoVacatedEstates
