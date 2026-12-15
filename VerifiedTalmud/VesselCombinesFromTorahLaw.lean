import VerifiedTalmud.Catalog
/-! 24a:4. View 0 is Rabbi Ḥanin, view 1 Rabbi Ḥiyya bar Abba. The flag marks contents in one vessel; only Rabbi Ḥanin treats the combination as Torah law. The mishna was taught from Rabbi Akiva’s testimony, so the combination is not Torah law on this view (view 1). -/
namespace Talmud.VesselCombinesFromTorahLaw
open Catalog

def words : List String := ["ופליגא", "דר'", "חנין", "אדר'", "חייא", "בר", "אבא", "דא\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "מעדותו", "של", "רבי", "עקיבא", "נשנית", "משנה", "זו:"]

abbrev combinesByTorah (view : Nat) (inVessel : Bool) : Bool := decide (view = 0) && inVessel

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hanin» then decide ((words.drop 1).take 2 = ["דר'", "חנין"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 4).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-akiva» then decide ((words.drop 15).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rebbi-hanin» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 3 = ["ופליגא", "דר'", "חנין"]) ∧
    (combinesByTorah 0 v = v ∧ combinesByTorah 1 v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rebbi-hanin» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 6 = ["מעדותו", "של", "רבי", "עקיבא", "נשנית", "משנה"]) ∧
    (combinesByTorah 1 v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.VesselCombinesFromTorahLaw
