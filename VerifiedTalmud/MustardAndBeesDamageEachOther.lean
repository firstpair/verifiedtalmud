import VerifiedTalmud.Catalog
/-! 18b:5–6. Rabbi Yosei (ben Ḥalafta) also holds that the one who damages must distance himself. The first flag says this party harms the other, the second that he is harmed by the other in turn. Steeping pools harm vegetables one way only; mustard and bees harm each other, so neither alone must withdraw. The first flag says the bees find the seed, the second that an eaten leaf grows back. They do not find the seed, and a leaf grows back, so no lasting harm is done. -/
namespace Talmud.MustardAndBeesDamageEachOther
open Catalog

def paragraph5 : List String := ["אלא", "לעולם", "ר'", "יוסי", "נמי", "על", "המזיק", "סבירא", "ליה", "והכי", "קאמר", "להו", "רבי", "יוסי", "לרבנן", "תינח", "משרה", "וירקא", "דהני", "מזקי", "הני", "והני", "לא", "מזקי", "הני", "אלא", "חרדל", "ודבורים", "תרוייהו", "מזקי", "אהדדי"]
def paragraph6 : List String := ["ורבנן", "דבורים", "לחרדל", "לא", "מזקי", "ליה", "אי", "בבינתא", "לא", "משכחא", "ליה", "אי", "בטרפא", "הדר", "פארי"]

def words : List String := paragraph5 ++ paragraph6
abbrev mustDistance (harmsOther harmedByOther : Bool) : Bool := harmsOther && !harmedByOther
abbrev lastingHarm (seedFound leafRegrows : Bool) : Bool := seedFound && !leafRegrows

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 9).take 6 = ["והכי", "קאמר", "להו", "רבי", "יוסי", "לרבנן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 25).take 6 = ["אלא", "חרדל", "ודבורים", "תרוייהו", "מזקי", "אהדדי"]) ∧
    (mustDistance true false = true ∧ mustDistance h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s l : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 37).take 9 = ["אי", "בבינתא", "לא", "משכחא", "ליה", "אי", "בטרפא", "הדר", "פארי"]) ∧
    (lastingHarm false l = false ∧ lastingHarm s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

end Talmud.MustardAndBeesDamageEachOther
