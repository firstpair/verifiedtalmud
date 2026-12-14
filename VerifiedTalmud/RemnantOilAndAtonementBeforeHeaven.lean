import VerifiedTalmud.Catalog
/-! 6b:2–3. Only if it was placed; Rabbi Yoḥanan ben Nuri holds it atones either way. The second flag marks placing. The man has atoned and needs no new offering, but not before Heaven unless the remnant was placed. -/
namespace Talmud.RemnantOilAndAtonementBeforeHeaven
open Catalog

def paragraph2 : List String := ["מי", "לא", "תנן", "(ויקרא", "יד,", "יח)", "והנותר", "בשמן", "אשר", "על", "כף", "וגו'", "לכפר", "עליו", "לפני", "ה'", "אם", "נתן", "כיפר", "ואם", "לא", "נתן", "לא", "כיפר", "דברי", "ר\"ע", "ר'", "יוחנן", "[בן", "נורי]", "אומר", "שירי", "מצוה", "הן", "בין", "ניתן", "בין", "שלא", "ניתן", "כיפר", "ומעלין", "עליו", "כאילו", "לא", "כיפר"]
def paragraph3 : List String := ["מאי", "כאילו", "לא", "כיפר", "אילימא", "דמבעי", "לאיתויי", "קרבן", "אחרינא", "האמרת", "בין", "ניתן", "בין", "לא", "ניתן", "כיפר", "אלא", "כיפר", "גברא", "לא", "כיפר", "קמי", "שמיא", "הכא", "נמי", "כיפר", "כו'"]

def words : List String := paragraph2 ++ paragraph3
abbrev atoned (followsBenNuri remnantPlaced : Bool) := followsBenNuri || remnantPlaced
abbrev atonedBeforeHeaven (atonedMan remnantPlaced : Bool) := atonedMan && remnantPlaced

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 24).take 2 = ["דברי", "ר\"ע"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 27).take 4 = ["יוחנן", "[בן", "נורי]", "אומר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 16).take 8 = ["אם", "נתן", "כיפר", "ואם", "לא", "נתן", "לא", "כיפר"]) ∧
    (atoned false r = r ∧ atoned true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (m r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 62).take 6 = ["כיפר", "גברא", "לא", "כיפר", "קמי", "שמיא"]) ∧
    (atonedBeforeHeaven m false = false ∧ atonedBeforeHeaven true r = r) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

end Talmud.RemnantOilAndAtonementBeforeHeaven
