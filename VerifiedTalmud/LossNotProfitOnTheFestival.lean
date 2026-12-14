import VerifiedTalmud.Catalog
/-! 2a:9–10. Labor to prevent loss is allowed, but not to increase profit, and even to prevent loss not with great effort. The first flag is preventing loss; the second great effort. Rav Huna says it is Rabbi Eliezer ben Ya’akov: water may be drawn from tree to tree, but not to water the whole field. Rabbi Eliezer ben Ya’akov is left unnamed, since the catalog has two identical entries for him. -/
namespace Talmud.LossNotProfitOnTheFestival
open Catalog

def paragraph9 : List String := ["מאן", "תנא", "דפסידא", "אין", "הרווחה", "לא", "ואפילו", "במקום", "פסידא", "מיטרח", "נמי", "לא", "טרחינן"]
def paragraph10 : List String := ["אמר", "רב", "הונא", "ר'", "אליעזר", "בן", "יעקב", "היא", "דתנן", "רבי", "אליעזר", "בן", "יעקב", "אומר", "מושכין", "את", "המים", "מאילן", "לאילן", "ובלבד", "שלא", "ישקה", "את", "השדה", "כולה"]

def words : List String := paragraph9 ++ paragraph10
abbrev permittedOnMoed (preventsLoss greatEffort : Bool) := preventsLoss && !greatEffort

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 13).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 2).take 4 = ["דפסידא", "אין", "הרווחה", "לא"]) ∧
    (permittedOnMoed true false = true ∧ permittedOnMoed false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 32).take 6 = ["ובלבד", "שלא", "ישקה", "את", "השדה", "כולה"]) ∧
    (permittedOnMoed l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LossNotProfitOnTheFestival
