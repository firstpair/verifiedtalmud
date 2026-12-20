import VerifiedTalmud.Catalog
/-! 42a:6. For the modeled ban on benefit compare an ordinary personal formulation and the express addition of a term after death. The test concerns entitlement to benefit under this vow. Test the proposed general distinction between Rav and Shmuel and Rabbi Yoḥanan and Reish Lakish. The explicit term supplies a counterexample to automatic lapse. The continuation narrows the disagreement about wording. -/
namespace Talmud.PossessionAndInheritance
open Catalog

def words : List String := ["ותו", "הא", "תנן", "דאדם", "אוסר", "דבר", "שברשותו", "לכשיצא", "מרשותו", "דתנן", "האומר", "לבנו", "קונם", "שאתה", "נהנה", "לי", "מת", "יירשנו", "בחייו", "ובמותו"]
def context42ap4 : List String := ["לימא", "בהא", "קמיפלגי", "דרב", "ושמואל", "סברי", "אדם", "אוסר", "דבר", "שברשותו", "אפילו", "לכשיצא", "מרשותו", "ורבי", "יוחנן", "ור\"ל", "סברי", "אין", "אדם", "אוסר", "דבר", "שברשותו", "לכשיצא", "מרשותו"]
def context42bp1 : List String := ["אם", "מת", "לא", "יירשנו", "שאני", "הכא", "דקא", "א\"ל", "בחייו", "ובמותו"]
def context42bp2 : List String := ["מכל", "מקום", "קשיא", "אלא", "בנכסים", "אלו", "כ\"ע", "לא", "פליגי", "כי", "פליגי", "בנכסי"]


def bars (alive explicitSurvival : Bool) := alive || explicitSurvival

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context42ap4.drop 3).take 1 = ["דרב"]) else
  if p = «shmuel-(amora)» then decide ((context42ap4.drop 4).take 1 = ["ושמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context42ap4.drop 13).take 2 = ["ורבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context42ap4.drop 15).take 1 = ["ור\"ל"]) else
  false

theorem wording (a : Bool) :
    ((context42bp1.drop 0).take 4 = ["אם", "מת", "לא", "יירשנו"] ∧
     (words.drop 12).take 8 = ["קונם", "שאתה", "נהנה", "לי", "מת", "יירשנו", "בחייו", "ובמותו"]) ∧
    (bars a false ≠ bars a true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem counterexample (e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context42bp1.drop 0).take 4 = ["אם", "מת", "לא", "יירשנו"] ∧
     (context42bp2.drop 4).take 5 = ["בנכסים", "אלו", "כ\"ע", "לא", "פליגי"] ∧
     (words.drop 3).take 6 = ["דאדם", "אוסר", "דבר", "שברשותו", "לכשיצא", "מרשותו"]) ∧
    (bars false e ≠ false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PossessionAndInheritance
