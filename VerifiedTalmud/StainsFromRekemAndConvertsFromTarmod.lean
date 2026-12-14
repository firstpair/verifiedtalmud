import VerifiedTalmud.Catalog
/-! 56b:11–12. The first flag marks Rabbi Yehuda’s view, the second a stain from Rekem. The first tanna holds them pure; Rabbi Yehuda impure, since its people are converts who err. Rabbi Yehuda of the mishna is rabbi-yehudah-b-ilai; Rabbi Meir rules on the Samaritans’ stains in the same mishna. The mishna speaks of Rekem without exception, even of Tarmod; Rabbi Yoḥanan (inference 1) infers that converts are accepted from Tarmod. -/
namespace Talmud.StainsFromRekemAndConvertsFromTarmod
open Catalog

def paragraph11 : List String := ["מתני׳", "כל", "הכתמין", "הבאין", "מרקם", "טהורין", "רבי", "יהודה", "מטמא", "מפני", "שהם", "גרים", "וטועין", "הבאין", "מבין", "העובדי", "כוכבים", "טהורין", "מבין", "ישראל", "ומבין", "הכותים", "רבי", "מאיר", "מטמא", "וחכמים", "מטהרים", "מפני", "שלא", "נחשדו", "על", "כתמיהן"]
def paragraph12 : List String := ["גמ׳", "קפסיק", "ותני", "אפילו", "מתרמוד", "א\"ר", "יוחנן", "זאת", "אומרת", "מקבלין", "גרים", "מתרמוד"]

def words : List String := paragraph11 ++ paragraph12
abbrev stainImpure (yehudaView fromRekem : Bool) : Bool := yehudaView && fromRekem
abbrev inferredBy (p : Person) : Nat := if p = «rabbi-yochanan-b-napacha» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 3 = ["רבי", "יהודה", "מטמא"]) else
  if p = «rabbi-meir» then decide ((words.drop 22).take 3 = ["רבי", "מאיר", "מטמא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 3 = ["יוחנן", "זאת", "אומרת"]) else
  false

theorem textualCase (y r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 8 = ["כל", "הכתמין", "הבאין", "מרקם", "טהורין", "רבי", "יהודה", "מטמא"]) ∧
    (stainImpure y r = true ↔ (y = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 41).take 3 = ["מקבלין", "גרים", "מתרמוד"]) ∧
    (inferredBy «rabbi-yochanan-b-napacha» = 1 ∧ stainImpure true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StainsFromRekemAndConvertsFromTarmod
