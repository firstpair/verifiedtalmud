import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 117a:5. Count the reeds and branches of Rabbi Yose bar Ḥanina and the boards of Rabbi Shimon ben Lakish. A true flag means both speak of the same place. The text says each follows his own locality. -/
namespace Talmud.CeilingByLocalCustom
open Catalog

def words : List String := ["רבי", "יוסי", "אומר", "התחתון", "נותן", "את", "התקרה", "כו':", "מאי", "תקרה", "רבי", "יוסי", "בר", "חנינא", "אמר", "קינים", "וסנאין", "וסטיני", "אמר", "רבי", "שמעון", "בן", "לקיש", "לווחים", "ולא", "פליגי", "מר", "כי", "אתריה", "ומר", "כי", "אתריה"]

abbrev realDispute (samePlace : Bool) := samePlace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 11).take 3 = ["יוסי", "בר", "חנינא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 20).take 3 = ["שמעון", "בן", "לקיש"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 4 = ["רבי", "יוסי", "אומר", "התחתון"]) else
  false

theorem textualCase (a b : Nat) :
    (participant «rabbi-yose-b-chalafta» = true) ∧
    ((inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 2 = ["מאי", "תקרה"]) ∧
    (a = 1 → b = 1 → a + b = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Bool) :
    (participant «rabbi-yose-b-chalafta» = true) ∧
    ((inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 24).take 8 = ["ולא", "פליגי", "מר", "כי", "אתריה", "ומר", "כי", "אתריה"]) ∧
    (realDispute p = false ↔ p = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CeilingByLocalCustom
