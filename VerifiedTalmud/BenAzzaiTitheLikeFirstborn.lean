import VerifiedTalmud.Catalog
/-! 21b:5–6. The first flag marks the verse that juxtaposes second tithe with the firstborn, the second marks an offering whose blood and portions go on the altar. The firstborn needs the altar, so it is eaten only inside the wall whatever the verse says. Second tithe needs no altar, so the inference from the firstborn can be refuted; only the juxtaposition in “And you shall eat before the Lord… the tithe of your grain… and the firstborn” confines it. Without that verse tithe would not be confined. -/
namespace Talmud.BenAzzaiTitheLikeFirstborn
open Catalog

def paragraph5 : List String := ["בן", "עזאי", "אומר", "יכול", "מעלה", "את", "מעשר", "שני", "ויאכלנו", "בכל", "הרואה", "ודין", "הוא", "בכור", "טעון", "הבאת", "מקום", "ומעשר", "טעון", "הבאת", "מקום", "מה", "בכור", "אינו", "נאכל", "אלא", "לפנים", "מן", "החומה", "אף", "מעשר", "אינו", "נאכל", "אלא", "לפנים", "מן", "החומה"]
def paragraph6 : List String := ["מה", "לבכור", "שכן", "טעון", "מתן", "דמים", "ואימורין", "לגבי", "מזבח", "תאמר", "במעשר", "דלא", "ת\"ל", "ואכלת", "לפני", "ה'", "אלהיך", "מעשר", "דגנך", "ותירושך", "ויצהרך", "ובכורות", "בקרך", "וצאנך", "מקיש", "מעשר", "לבכור", "מה", "בכור", "אינו", "נאכל", "אלא", "לפנים", "מן", "החומה", "אף", "מעשר", "אינו", "נאכל", "אלא", "לפנים", "מן", "החומה"]

def words : List String := paragraph5 ++ paragraph6
abbrev onlyInsideWall (juxtaposedToFirstborn needsAltar : Bool) := juxtaposedToFirstborn || needsAltar

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 0).take 3 = ["בן", "עזאי", "אומר"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 0).take 11 = ["בן", "עזאי", "אומר", "יכול", "מעלה", "את", "מעשר", "שני", "ויאכלנו", "בכל", "הרואה"]) ∧
    (onlyInsideWall j true = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (j : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 61).take 3 = ["מקיש", "מעשר", "לבכור"]) ∧
    (onlyInsideWall j false = j ∧ onlyInsideWall false false = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.BenAzzaiTitheLikeFirstborn
