import VerifiedTalmud.Catalog
/-! 18b:7. He told ten men to write a bill of divorce for his wife; two signed on that day, so the remaining eight signed later. The case came before Rabbi Yehoshua ben Levi. The others signed at intervals up to ten days later; the definition marks a day of signing within that delay. -/
namespace Talmud.TenScribesTwoSignedThatDay
open Catalog

def words : List String := ["ההוא", "דאמר", "להו", "לעשרה", "כתבו", "גט", "לאשתי", "חתום", "בי", "תרי", "מינייהו", "ביומיה", "ואינך", "מכאן", "ועד", "עשרה", "ימים", "אתא", "לקמיה", "דרבי", "יהושע", "בן", "לוי", "אמר", "ליה"]

abbrev laterSigners (total sameDay : Nat) : Nat := total - sameDay
abbrev withinDelay (day : Nat) : Bool := day ≤ 10

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 19).take 4 = ["דרבי", "יהושע", "בן", "לוי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 7).take 5 = ["חתום", "בי", "תרי", "מינייהו", "ביומיה"]) ∧
    (laterSigners 10 2 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 12).take 5 = ["ואינך", "מכאן", "ועד", "עשרה", "ימים"]) ∧
    (withinDelay 10 = true ∧ withinDelay 11 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenScribesTwoSignedThatDay
