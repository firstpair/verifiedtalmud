import VerifiedTalmud.Catalog
/-! 69a:3–4. A bird pinched by a non-priest or by a disqualified priest does not render garments impure in the throat; the flags mark the two pinchers. Of a handful removed by a non-priest and a bird pinched by one, the handful is taken down from the altar and the bird is not. Ḥizkiya is taken to be Ḥizkiya son of Rabbi Ḥiyya, and Rabbi Yitzḥak the Amora. -/
namespace Talmud.HeardTwoRulingsOnNonPriests
open Catalog

def paragraph3 : List String := ["תניא", "כוותיה", "דרבי", "יוחנן", "מלקה", "זר", "מלקה", "פסול", "הפיגול", "והנותר", "והטמא", "אין", "מטמאין", "אבית", "הבליעה"]
def paragraph4 : List String := ["א\"ר", "יצחק", "שמעתי", "שתים", "אחת", "קמיצת", "זר", "ואחת", "מליקת", "זר", "אחת", "תרד", "ואחת", "לא", "תרד", "ולא", "ידענא", "אמר", "חזקיה", "מסתברא", "קמיצה", "תרד", "מליקה", "לא", "תרד"]

def words : List String := paragraph3 ++ paragraph4
abbrev impartsInThroat (byNonPriest byUnfit : Bool) : Bool := !(byNonPriest || byUnfit)
abbrev comesDown (byNonPriest isHandful : Bool) : Bool := byNonPriest && isHandful

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["דרבי", "יוחנן"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 16).take 2 = ["יצחק", "שמעתי"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 33).take 1 = ["חזקיה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 4).take 4 = ["מלקה", "זר", "מלקה", "פסול"]) ∧
    (impartsInThroat a b = false ↔ a = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 35).take 5 = ["קמיצה", "תרד", "מליקה", "לא", "תרד"]) ∧
    (comesDown true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HeardTwoRulingsOnNonPriests
