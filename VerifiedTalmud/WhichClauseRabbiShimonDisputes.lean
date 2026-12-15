import VerifiedTalmud.Catalog
/-! 111b:5–7. The flags mark pinching the bird’s nape inside and following Rabbi Shimon. On this reading he makes one who pinched outside and offered outside liable, as one who pinched inside is. Rabbi Shimon (ר״ש in the mishna) is taken as Rabbi Shimon bar Yoḥai. On this reading he exempts one who pinched inside and offered outside, as one who pinched outside is exempt; the Gemara then objects that his wording would have been different. -/
namespace Talmud.WhichClauseRabbiShimonDisputes
open Catalog

def paragraph5 : List String := ["ר\"ש", "אומר", "[וכו']:", "אהיכא", "קאי"]
def paragraph6 : List String := ["אילימא", "ארישא", "קאי", "המולק", "עוף", "בפנים", "והעלה", "בחוץ", "חייב", "מלק", "בחוץ", "והעלה", "בחוץ", "פטור", "וא\"ל", "ר\"ש", "כי", "היכי", "דפנים", "מיחייב", "בחוץ", "נמי", "מיחייב", "האי", "כל", "שחייבין", "עליו", "בחוץ", "כל", "שחייבין", "עליו", "בפנים", "מיבעי", "ליה"]
def paragraph7 : List String := ["אלא", "כי", "היכי", "דבחוץ", "לא", "מיחייב", "בפנים", "נמי", "לא", "ליחייב", "האי", "כל", "שאין", "חייבין", "עליו", "בחוץ", "מיבעי", "ליה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev liable (pinchedInside shimonView : Bool) : Bool := pinchedInside || shimonView
abbrev liableAlt (pinchedInside shimonView : Bool) : Bool := pinchedInside && !shimonView
abbrev sage : Person := «shimon-bar-yochai»

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 21).take 7 = ["כי", "היכי", "דפנים", "מיחייב", "בחוץ", "נמי", "מיחייב"]) ∧
    (sage = «shimon-bar-yochai» ∧ liable true false = true ∧ liable false false = false ∧ liable false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 40).take 9 = ["כי", "היכי", "דבחוץ", "לא", "מיחייב", "בפנים", "נמי", "לא", "ליחייב"]) ∧
    (liableAlt true false = true ∧ liableAlt true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhichClauseRabbiShimonDisputes
