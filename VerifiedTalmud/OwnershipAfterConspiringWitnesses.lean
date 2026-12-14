import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24a:13–14. The first flag marks a judgment on many people, the second a matter depending on the owner alone. The townspeople had despaired of their property, so whoever seizes it acquires it. The Hebrew writes רבה בר איתי; he is taken as the catalog’s Rava bar Itai, as the English reads. Here the matter depends on him alone; he knows he did not sin and does not renounce the ox. -/
namespace Talmud.OwnershipAfterConspiringWitnesses
open Catalog

def paragraph13 : List String := ["ומאי", "שנא", "מהא", "דאמר", "רבה", "בר", "איתי", "אמר", "ר\"ל", "עיר", "הנדחת", "שהוזמו", "עדיה", "כל", "המחזיק", "בה", "זכה", "בה"]
def paragraph14 : List String := ["עיר", "הנדחת", "דרבים", "נינהו", "כל", "חד", "אמר", "בדעתיה", "אנא", "לא", "חטאי", "אחרינא", "חטא", "ומפקר", "ממוניה", "אבל", "הכא", "דבדידיה", "תליא", "מילתא", "הוא", "בעצמו", "מידע", "ידע", "דלא", "רבע", "ולא", "מפקר", "ליה", "וטרח", "ומייתי", "עדים"]

def words : List String := paragraph13 ++ paragraph14
abbrev renounced (communal dependsOnHim : Bool) : Bool := communal && !dependsOnHim

def inPassage (p : Person) : Bool :=
  if p = «rava-b-itai» then decide ((words.drop 4).take 3 = ["רבה", "בר", "איתי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 1 = ["ר\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rava-b-itai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 5 = ["כל", "המחזיק", "בה", "זכה", "בה"]) ∧
    (renounced true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rava-b-itai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 38).take 4 = ["הוא", "בעצמו", "מידע", "ידע"]) ∧
    (renounced c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.OwnershipAfterConspiringWitnesses
