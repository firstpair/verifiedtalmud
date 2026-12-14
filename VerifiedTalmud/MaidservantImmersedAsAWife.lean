import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 45b:10–12. The first flag says she immersed for conversion, the second that she immersed for her menstrual impurity. Following Rav Asi, immersion for menstruation suffices. The slave belonged to Rabbi Ḥiyya bar Ami, taken to be the catalog’s Rav Ḥiyya bar Ami. Her daughter is the child of a Jewish woman and a gentile or slave, and such a child is fit; with a Jewish mother the child is fit whoever the father is. -/
namespace Talmud.MaidservantImmersedAsAWife
open Catalog

def paragraph10 : List String := ["עבדיה", "דרבי", "חייא", "בר", "אמי", "אטבלה", "לההיא", "עובדת", "כוכבים", "לשם", "אנתתא", "אמר", "רב", "יוסף", "יכילנא", "לאכשורי", "בה", "ובברתה"]
def paragraph11 : List String := ["בה", "כדרב", "אסי", "דאמר", "רב", "אסי", "מי", "לא", "טבלה", "לנדותה"]
def paragraph12 : List String := ["בברתה", "עובד", "כוכבים", "ועבד", "הבא", "על", "בת", "ישראל", "הולד", "כשר"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev convertValid (forConversion forNidda : Bool) : Bool := forConversion || forNidda
abbrev childFit (gentileFather jewishMother : Bool) : Bool := jewishMother || !gentileFather

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-ami» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אמי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 11).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rav-assi» then decide ((words.drop 19).take 2 = ["כדרב", "אסי"]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-ami» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 24).take 4 = ["מי", "לא", "טבלה", "לנדותה"]) ∧
    (convertValid false true = true ∧ convertValid false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rav-hiyya-b-ami» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 28).take 10 = ["בברתה", "עובד", "כוכבים", "ועבד", "הבא", "על", "בת", "ישראל", "הולד", "כשר"]) ∧
    (childFit g true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.MaidservantImmersedAsAWife
