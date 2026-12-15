import VerifiedTalmud.Catalog
/-! 38b:11–13. The flag marks that some residents are converts who err in the laws of purity. For that reason Rabbi Yehuda (bar Ilai) treats the stains as impure. The flag marks that Samaritans are true converts. Rabbi Meir declares the stains from among Samaritans impure, as he does those of Jews, which shows he holds them to be true converts. -/
namespace Talmud.RekemStainsAndSamaritanConverts
open Catalog

def paragraph11 : List String := ["ורמינהי", "כל", "הכתמים", "הבאים", "מרקם", "טהורים", "רבי", "יהודה", "מטמא", "מפני", "שהן", "גרים", "וטועים"]
def paragraph12 : List String := ["מבין", "הנכרים", "טהורים", "מבין", "ישראל", "ומבין", "הכותים", "ר\"מ", "מטמא", "וחכמים", "מטהרין", "שלא", "נחשדו", "(ישראל)", "על", "כתמיהן"]
def paragraph13 : List String := ["אלמא", "קסבר", "ר\"מ", "כותים", "גרי", "אמת", "הם"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev rekemImpure (p : Person) (convertsErring : Bool) : Bool := decide (p = «rabbi-yehudah-b-ilai») && convertsErring
abbrev samaritanStainImpure (p : Person) (trueConverts : Bool) : Bool := decide (p = «rabbi-meir») && trueConverts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 20).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 7 = ["רבי", "יהודה", "מטמא", "מפני", "שהן", "גרים", "וטועים"]) ∧
    (rekemImpure «rabbi-yehudah-b-ilai» c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 29).take 7 = ["אלמא", "קסבר", "ר\"מ", "כותים", "גרי", "אמת", "הם"]) ∧
    (samaritanStainImpure «rabbi-meir» t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.RekemStainsAndSamaritanConverts
