import VerifiedTalmud.Catalog
/-! 13b:5–6. The first flag selects his report; the second marks an inner sin offering, whose blood is sprinkled inside. Piggul is learned from peace offerings, where dipping the finger plays no part, so on that reasoning it cannot create piggul in a sin offering. The Rav Pada of this line is not named. -/
namespace Talmud.DippingTheFingerAndPiggul
open Catalog

def paragraph5 : List String := ["א\"ר", "יהודה", "בריה", "דרבי", "חייא", "שמעתי", "שטבילת", "אצבע", "מפגלת", "בחטאת", "פנימית"]
def paragraph6 : List String := ["שמעה", "אילפא", "אמרה", "קמיה", "דרב", "פדא", "אמר", "כלום", "למדנו", "פיגול", "אלא", "משלמים", "מה", "שלמים", "אין", "טבילת", "אצבע", "מפגלת", "בהן", "אף", "חטאת", "אין", "טבילת", "אצבע", "מפגלת", "בהן"]

def words : List String := paragraph5 ++ paragraph6
abbrev dippingDisqualifies (yehudaReport innerSinOffering : Bool) : Bool := yehudaReport && innerSinOffering

def inPassage (p : Person) : Bool :=
  if p = «yehudah-b-hiyya» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  if p = «ilfa» then decide ((words.drop 12).take 1 = ["אילפא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «yehudah-b-hiyya» = true ∧
     inPassage «ilfa» = true ∧
     (words.drop 6).take 5 = ["שטבילת", "אצבע", "מפגלת", "בחטאת", "פנימית"]) ∧
    (dippingDisqualifies true i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «yehudah-b-hiyya» = true ∧
     inPassage «ilfa» = true ∧
     (words.drop 23).take 7 = ["מה", "שלמים", "אין", "טבילת", "אצבע", "מפגלת", "בהן"]) ∧
    (dippingDisqualifies false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.DippingTheFingerAndPiggul
