import VerifiedTalmud.Catalog
/-! 16a:9. Let w of the five categories be forewarned. Every category is counted once. Count the six animals named at the end of the teaching. The dispute of Rabbi Tarfon and the Rabbis concerns a separate clause. -/
namespace Talmud.FiveInnocuousCount
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "חמשה", "תמים", "הן", "ואם", "הועדו", "חמשתן", "מועדין", "ושן", "ורגל", "מועדין", "מתחילתן", "וזהו", "שור", "המועד", "ושור", "המזיק", "ברשות", "הניזק", "מחלוקת", "רבי", "טרפון", "ורבנן", "ויש", "מועדין", "אחרים", "כיוצא", "באלו", "הזאב", "והארי", "הדוב", "והנמר", "והברדלס", "והנחש"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 23).take 1 = ["טרפון"]) else
  false

theorem textualCase (t w : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 3).take 7 = ["חמשה", "תמים", "הן", "ואם", "הועדו", "חמשתן", "מועדין"]) ∧
    (t = 5 → w ≤ t → (t - w) + w = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n t : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 30).take 6 = ["הזאב", "והארי", "הדוב", "והנמר", "והברדלס", "והנחש"]) ∧
    (n = 6 → t = 5 → n + t = 11) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FiveInnocuousCount
