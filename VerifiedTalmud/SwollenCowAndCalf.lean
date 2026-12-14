import VerifiedTalmud.Catalog
/-! 47a:8. A false first flag marks the gain from fattening, which all give to the owner of the cow. The second flag follows Rav Aḥa son of Rav Ika, whose view is the law, against Rav Pappa. -/
namespace Talmud.SwollenCowAndCalf
open Catalog

def words : List String := ["פשיטא", "פרה", "דחד", "וולד", "דחד", "פיטמא", "לבעל", "פרה", "נפחא", "מאי", "רב", "פפא", "אמר", "לבעל", "פרה", "רב", "אחא", "בריה", "דרב", "איקא", "אמר", "חולקין", "והלכתא", "חולקין:"]

abbrev divided (swelling followsRavAha : Bool) := swelling && followsRavAha

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 10).take 3 = ["רב", "פפא", "אמר"]) else
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 16).take 4 = ["אחא", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 5).take 3 = ["פיטמא", "לבעל", "פרה"]) ∧
    (divided false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 20).take 4 = ["אמר", "חולקין", "והלכתא", "חולקין:"]) ∧
    (divided true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SwollenCowAndCalf
