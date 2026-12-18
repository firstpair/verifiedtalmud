import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 87b:7. Rabbi Yoḥanan allows shouldering a load on a place short of four by four, subject to the separate restriction on exchange. Either short dimension suffices. Adding one handbreadth of width changes the size test exactly at width three with length at least four. -/
namespace Talmud.ShoulderingOnANarrowPlace
open Catalog

def words : List String := ["ואזדא", "רבי", "יוחנן", "לטעמיה", "דכי", "אתא", "רב", "דימי", "אמר", "רבי", "יוחנן", "מקום", "שאין", "בו", "ארבעה", "על", "ארבעה", "מותר", "לבני", "רה\"ר", "ולבני", "רה\"י", "לכתף", "עליו", "ובלבד", "שלא", "יחליפו"]

def narrow (w l : Nat) := ¬ (4 ≤ w ∧ 4 ≤ l)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רבי", "יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 6).take 2 = ["רב", "דימי"]) else
  false

theorem textualCase (w l : Nat) :
    (participant «rav-dimi» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 6 = ["מקום", "שאין", "בו", "ארבעה", "על", "ארבעה"] ∧
     (words.drop 22).take 5 = ["לכתף", "עליו", "ובלבד", "שלא", "יחליפו"]) ∧
    (narrow w l ↔ w ≤ 3 ∨ l ≤ 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold narrow
  omega

theorem consequence (w l : Nat) :
    (participant «rav-dimi» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 6 = ["מקום", "שאין", "בו", "ארבעה", "על", "ארבעה"] ∧
     (words.drop 17).take 7 = ["מותר", "לבני", "רה\"ר", "ולבני", "רה\"י", "לכתף", "עליו"]) ∧
    ((narrow w l ∧ ¬ narrow (w+1) l) ↔ w = 3 ∧ 4 ≤ l)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold narrow
  omega

end Talmud.ShoulderingOnANarrowPlace
