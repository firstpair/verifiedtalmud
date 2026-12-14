import VerifiedTalmud.Catalog
/-! 63a:7. The flags record pulling the goods and the seller designating a corner for them. The revised answer replaces pulling with a designated corner. -/
namespace Talmud.HunaDesignatedCorner
open Catalog

def words : List String := ["מיתיבי", "כולם", "אם", "יש", "לו", "מותר", "אמר", "רב", "הונא", "אמר", "רב", "בשמשך", "אי", "בשמשך", "צריכא", "למימר", "אלא", "כגון", "שיחד", "לו", "קרן", "זוית"]

abbrev secured (pulled designated : Bool) := pulled || designated

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 7).take 2 = ["רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 9).take 3 = ["אמר", "רב", "בשמשך"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 6 = ["אמר", "רב", "הונא", "אמר", "רב", "בשמשך"]) ∧
    (secured true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 5 = ["כגון", "שיחד", "לו", "קרן", "זוית"]) ∧
    (secured false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HunaDesignatedCorner
