import VerifiedTalmud.Catalog
/-! 101b:19–20. The flags mark work needing a craftsman and a duty on the one who lives there. Rav Mesharshya says the mezuza is the dweller’s duty, so the tenant provides it either way. Cutting a place for the mezuza needs no craftsman, so the tenant makes it; only craftsman’s work that is not the dweller’s duty falls on the landlord. -/
namespace Talmud.MezuzahAndItsPlace
open Catalog

def paragraph19 : List String := ["בעו", "מיניה", "מרב", "ששת", "מזוזה", "על", "מי", "מזוזה", "האמר", "רב", "משרשיא", "מזוזה", "חובת", "הדר", "היא", "אלא", "מקום", "מזוזה", "על", "מי"]
def paragraph20 : List String := ["אמר", "להו", "רב", "ששת", "תניתוה", "דבר", "שאין", "מעשה", "אומן", "השוכר", "עושהו", "והאי", "נמי", "לאו", "מעשה", "אומן", "הוא", "אפשר", "הוא"]

def words : List String := paragraph19 ++ paragraph20
abbrev tenantMakes (craftsmanWork dwellersDuty : Bool) := !craftsmanWork || dwellersDuty

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 2 = ["מרב", "ששת"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 8).take 3 = ["האמר", "רב", "משרשיא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 11).take 9 = ["מזוזה", "חובת", "הדר", "היא", "אלא", "מקום", "מזוזה", "על", "מי"]) ∧
    (tenantMakes c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 25).take 6 = ["דבר", "שאין", "מעשה", "אומן", "השוכר", "עושהו"]) ∧
    (tenantMakes false d = true ∧ tenantMakes true false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MezuzahAndItsPlace
