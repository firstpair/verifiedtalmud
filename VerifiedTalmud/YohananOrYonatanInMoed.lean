import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 4b:15–16. Count each of the four names once. The variant removes Rabbi Yoḥanan and inserts Rabbi Yonatan. Rav Ḥaviva is taken as the plain entry of that name. -/
namespace Talmud.YohananOrYonatanInMoed
open Catalog

def paragraph15 : List String := ["אתמר", "רב", "ורבי", "חנינא", "ורבי", "יוחנן", "ורב", "חביבא", "מתנו"]
def paragraph16 : List String := ["בכולה", "סדר", "מועד", "כל", "כי", "האי", "זוגא", "חלופי", "רבי", "יוחנן", "ומעיילי", "רבי", "יונתן"]

def words : List String := paragraph15 ++ paragraph16
abbrev inList (variant : Bool) (p : Person) : Bool := decide (p = «rav») || decide (p = «rabbi-chanina-b-chama») || decide (p = «rav-haviva») || (variant && decide (p = «rabbi-yonatan-moed-variant»)) || (!variant && decide (p = «rabbi-yochanan-b-napacha»))

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["רב", "ורבי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 3).take 1 = ["חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 3 = ["ורבי", "יוחנן", "ורב"]) else
  if p = «rav-haviva» then decide ((words.drop 7).take 1 = ["חביבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yonatan-moed-variant» then decide ((paragraph16.drop 11).take 2 = ["רבי", "יונתן"]) else
  false

theorem textualCase (a b c d : Nat) :
    (participant «rabbi-yonatan-moed-variant» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-haviva» = true ∧
     (words.drop 1).take 8 = ["רב", "ורבי", "חנינא", "ורבי", "יוחנן", "ורב", "חביבא", "מתנו"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (participant «rabbi-yonatan-moed-variant» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-haviva» = true ∧
     (words.drop 16).take 6 = ["חלופי", "רבי", "יוחנן", "ומעיילי", "רבי", "יונתן"]) ∧
    (inList false «rabbi-yochanan-b-napacha» = true ∧ inList true «rabbi-yochanan-b-napacha» = false ∧ inList true «rav» = true ∧ inList true «rabbi-yonatan-moed-variant» = true ∧ inList false «rabbi-yonatan-moed-variant» = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananOrYonatanInMoed
