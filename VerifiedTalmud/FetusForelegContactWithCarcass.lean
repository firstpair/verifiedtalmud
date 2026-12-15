import VerifiedTalmud.Catalog
/-! 68b:1–2. The flags mark that we follow Rabbi Meir and that the foreleg is not permitted by the mother’s slaughter. Then the flesh has the impurity of contact with a carcass. The flags mark that we follow the Rabbis and that the mother was slaughtered. Then it is only contact with a slaughtered tereifa, which is pure. -/
namespace Talmud.FetusForelegContactWithCarcass
open Catalog

def paragraph1 : List String := ["הבשר", "מגע", "נבלה", "דברי", "רבי", "מאיר"]
def paragraph2 : List String := ["וחכמים", "אומרים", "מגע", "טרפה", "שחוטה"]

def words : List String := paragraph1 ++ paragraph2
abbrev carcassContact (meirView forelegForbidden : Bool) : Bool := meirView && forelegForbidden
abbrev slaughteredTreifaContact (rabbisView slaughtered : Bool) : Bool := rabbisView && slaughtered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (m f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 3 = ["הבשר", "מגע", "נבלה"]) ∧
    (carcassContact m f = true ↔ m = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

theorem consequence (r s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 5 = ["וחכמים", "אומרים", "מגע", "טרפה", "שחוטה"]) ∧
    (slaughteredTreifaContact r s = true ↔ r = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.FetusForelegContactWithCarcass
