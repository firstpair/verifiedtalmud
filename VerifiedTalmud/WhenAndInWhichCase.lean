import VerifiedTalmud.Catalog
/-! 25a:1–3. True represents אימתי and false represents במה. Compare the initial generalization with Yohanan’s narrower rule. Test compatibility with the two initial readings only. The answer permits another speaker to reject their premise. -/
namespace Talmud.WhenAndInWhichCase
open Catalog

def paragraph1 : List String := ["אימתי", "ובמה", "אינו", "אלא", "לפרש", "דברי", "חכמים"]
def paragraph2 : List String := ["רבי", "יוחנן", "אמר", "אימתי", "לפרש", "ובמה", "לחלוק", "ודכולי", "עלמא", "אימתי", "לפרש", "הוא"]
def paragraph3 : List String := ["גברא", "אגברא", "קא", "רמית", "מר", "סבר", "פליגי", "ומר", "סבר", "לא", "פליגי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev explains (yohanan whenTerm : Bool) := !yohanan || whenTerm
abbrev compatible (disputes : Bool) := !disputes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 7 = ["אימתי", "ובמה", "אינו", "אלא", "לפרש", "דברי", "חכמים"] ∧
     (words.drop 7).take 7 = ["רבי", "יוחנן", "אמר", "אימתי", "לפרש", "ובמה", "לחלוק"]) ∧
    (explains false w ≠ explains true w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (d y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 5 = ["ודכולי", "עלמא", "אימתי", "לפרש", "הוא"] ∧
     (words.drop 19).take 11 = ["גברא", "אגברא", "קא", "רמית", "מר", "סבר", "פליגי", "ומר", "סבר", "לא", "פליגי"]) ∧
    (compatible d = explains y true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases y <;> decide

end Talmud.WhenAndInWhichCase
