import VerifiedTalmud.Catalog
/-! 80b:16. Rabbi Shmuel bar Naḥmani reports Rabbi Yonatan’s rule for a town in the Land of Israel. Three accessible sides leave the requirement dependent on the fourth. A missing direction defeats the requirement regardless of how the other three are supplied. The test tracks covered directions, without counting individual roads. -/
namespace Talmud.RoadAccessOnFourSides
open Catalog

def words : List String := ["אמר", "רבי", "שמואל", "בר", "נחמני", "אמר", "רבי", "יונתן", "הלוקח", "עיר", "בארץ", "ישראל", "כופין", "אותו", "ליקח", "לה", "דרך", "מארבע", "רוחותיה", "משום", "ישוב", "ארץ", "ישראל:"]

def connected (n s e w : Bool) := n && s && e && w

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 4 = ["רבי", "שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 6).take 2 = ["רבי", "יונתן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 8).take 4 = ["הלוקח", "עיר", "בארץ", "ישראל"] ∧
     (words.drop 12).take 7 = ["כופין", "אותו", "ליקח", "לה", "דרך", "מארבע", "רוחותיה"]) ∧
    (connected true true true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s e w : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 17).take 6 = ["מארבע", "רוחותיה", "משום", "ישוב", "ארץ", "ישראל:"]) ∧
    (connected false s e w = false ∧ connected s e w false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> cases w <;> decide

end Talmud.RoadAccessOnFourSides
