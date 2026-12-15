import VerifiedTalmud.Catalog
/-! 47a:20. Rabbi Yoḥanan transmits Rabbi Shimon ben Yehotzadak’s rule concerning prohibition through worship. Read the spring on private land with the aligned edition. None denotes absence of a decision from the cited rule. -/
namespace Talmud.PublicWaterAndThePrivateSpring
open Catalog

def words : List String := ["ומי", "מיתסרי", "והא", "א\"ר", "יוחנן", "משום", "ר\"ש", "בן", "יהוצדק", "מים", "של", "רבים", "אין", "נאסרין", "לא", "צריכא", "דקא", "נבעי", "מארעא:"]

abbrev prohibition (communal : Bool) : Option Bool := if communal then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 6).take 3 = ["ר\"ש", "בן", "יהוצדק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 3).take 6 = ["א\"ר", "יוחנן", "משום", "ר\"ש", "בן", "יהוצדק"] ∧
     (words.drop 9).take 5 = ["מים", "של", "רבים", "אין", "נאסרין"]) ∧
    (prohibition true = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 14).take 5 = ["לא", "צריכא", "דקא", "נבעי", "מארעא:"]) ∧
    (prohibition c = none ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PublicWaterAndThePrivateSpring
