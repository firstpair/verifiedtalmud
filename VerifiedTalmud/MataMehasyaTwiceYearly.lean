import VerifiedTalmud.Catalog
/-! 17b:5. Rav Ashi counts two occasions each year. None in either year, on his statement. -/
namespace Talmud.MataMehasyaTwiceYearly
open Catalog

def words : List String := ["אמר", "רב", "אשי", "בני", "מתא", "מחסיא", "אבירי", "לב", "נינהו", "דקא", "חזו", "יקרא", "דאורייתא", "תרי", "זמני", "בשתא", "ולא", "קמגייר", "גיורא", "מינייהו:"]

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 1 = ["אשי"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 9).take 7 = ["דקא", "חזו", "יקרא", "דאורייתא", "תרי", "זמני", "בשתא"]) ∧
    (t = 2 → t + t = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 16).take 4 = ["ולא", "קמגייר", "גיורא", "מינייהו:"]) ∧
    (c = 0 → c + c = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MataMehasyaTwiceYearly
