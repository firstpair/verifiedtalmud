import VerifiedTalmud.Catalog
/-! 28a:2–3. The first flag marks the afternoon service, the second a lone reader. Morning and additional services read from the scroll; the afternoon reads by heart. Rabbi Yose’s objection: no lone reader recites Torah by heart in public; all enter and recite it together like the Shema. -/
namespace Talmud.AfternoonReadingByHeart
open Catalog

def paragraph2 : List String := ["פרשה", "גדולה", "קורין", "אותה", "בשנים", "בשחרית", "ובמוסף", "ובמנחה", "קורין", "על", "פיהן", "כו':", "איבעיא", "להו", "היכי", "קאמר", "בשחרית", "ובמוסף", "קורין", "אותה", "בספר", "ובמנחה", "קורין", "אותה", "על", "פה", "כקורין", "את", "שמע", "או", "דלמא", "הכי", "קתני", "בשחרית", "קורין", "אותה", "בספר", "ובמוסף", "ובמנחה", "קורין", "אותה", "על", "פה", "כקורין", "את", "שמע"]
def paragraph3 : List String := ["תא", "שמע", "דתניא", "בשחרית", "ובמוסף", "נכנסין", "לבית", "הכנסת", "וקורין", "כדרך", "שקורין", "כל", "השנה", "ובמנחה", "יחיד", "קורא", "אותה", "על", "פה", "אמר", "ר'", "יוסי", "וכי", "יחיד", "יכול", "לקרות", "דברי", "תורה", "על", "פה", "בצבור", "אלא", "כולן", "נכנסין", "וקורין", "אותה", "על", "פה", "כקורין", "את", "שמע:"]

def words : List String := paragraph2 ++ paragraph3
abbrev fromScroll (afternoon singleReader : Bool) := !afternoon && !singleReader

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 67).take 1 = ["יוסי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 16).take 10 = ["בשחרית", "ובמוסף", "קורין", "אותה", "בספר", "ובמנחה", "קורין", "אותה", "על", "פה"]) ∧
    (fromScroll false false = true ∧ fromScroll true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 68).take 9 = ["וכי", "יחיד", "יכול", "לקרות", "דברי", "תורה", "על", "פה", "בצבור"]) ∧
    (fromScroll a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AfternoonReadingByHeart
