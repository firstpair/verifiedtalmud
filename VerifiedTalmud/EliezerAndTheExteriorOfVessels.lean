import VerifiedTalmud.Catalog
/-! 7b:15–16. The first flag marks a liquid, the second the Torah level. By Torah law neither food nor liquid makes a vessel impure. The Sages decreed for liquids, which readily become impure, and not for foods. Plain Rabbi Eliezer here is Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.EliezerAndTheExteriorOfVessels
open Catalog

def paragraph15 : List String := ["ורבי", "אליעזר", "אחורי", "כלים", "דרבנן", "וטבול", "יום", "דאורייתא", "ורבנן", "מדאורייתא", "לא", "עבדינן", "קל", "וחומר", "דמדאורייתא", "אין", "אוכל", "מטמא", "כלי", "ואין", "משקה", "מטמא", "כלי"]
def paragraph16 : List String := ["ורבנן", "הוא", "דגזור", "גזרה", "משום", "משקין", "דזב", "וזבה", "משקין", "דעלולין", "לקבל", "טומאה", "גזרו", "בהו", "רבנן", "אוכלין", "דאין", "עלולין", "לקבל", "טומאה", "לא", "גזרו", "בהו", "רבנן"]

def words : List String := paragraph15 ++ paragraph16
abbrev decreedImpure (isLiquid byTorah : Bool) : Bool := isLiquid && !byTorah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 2 = ["ורבי", "אליעזר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 9 = ["דמדאורייתא", "אין", "אוכל", "מטמא", "כלי", "ואין", "משקה", "מטמא", "כלי"]) ∧
    (decreedImpure l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 31).take 7 = ["משקין", "דעלולין", "לקבל", "טומאה", "גזרו", "בהו", "רבנן"]) ∧
    (decreedImpure true false = true ∧ decreedImpure false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EliezerAndTheExteriorOfVessels
