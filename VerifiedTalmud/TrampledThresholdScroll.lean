import VerifiedTalmud.Catalog
/-! 98a:2–3. Count the first and last clauses for Rabbi Shimon and the middle clause for Rabbi Yehuda. Number the clauses one to three. Rabba then avoids the split by setting the case on a trampled threshold. -/
namespace Talmud.TrampledThresholdScroll
open Catalog

def paragraph2 : List String := ["רישא", "וסיפא", "רבי", "שמעון", "מציעתא", "רבי", "יהודה", "אמר", "רב", "יהודה", "אין", "רישא", "וסיפא", "ר\"ש", "מציעתא", "רבי", "יהודה"]
def paragraph3 : List String := ["רבה", "אמר", "הכא", "באיסקופה", "הנדרסת", "עסקינן", "ומשום", "בזיון", "כתבי", "הקדש", "שרו", "רבנן"]

def words : List String := paragraph2 ++ paragraph3
abbrev clauseIsShimon (n : Nat) : Bool := n != 2

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 2 = ["רבי", "שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 3 = ["מציעתא", "רבי", "יהודה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 17).take 2 = ["רבה", "אמר"]) else
  false

theorem textualCase (s y : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 7 = ["רישא", "וסיפא", "רבי", "שמעון", "מציעתא", "רבי", "יהודה"]) ∧
    (s = 2 → y = 1 → s + y = 3 ∧ y < s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 20).take 3 = ["באיסקופה", "הנדרסת", "עסקינן"]) ∧
    (clauseIsShimon 1 = true ∧ clauseIsShimon 2 = false ∧ clauseIsShimon 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TrampledThresholdScroll
