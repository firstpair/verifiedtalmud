import VerifiedTalmud.Catalog
/-! 27a:23–24. The first flag marks a group of townspeople, the second their return home. They give, and when they return they bring the money home to support their own poor. Rabbi Meir is cited by abbreviation and not linked. The baraita adds that an individual gives to the poor of the town he visited and does not bring it back. -/
namespace Talmud.CharityAssessedAwayFromHome
open Catalog

def paragraph23 : List String := ["אמר", "רבי", "יוחנן", "משום", "ר\"מ", "בני", "העיר", "שהלכו", "לעיר", "אחרת", "ופסקו", "עליהן", "צדקה", "נותנין", "וכשהן", "באין", "מביאין", "אותה", "עמהן", "ומפרנסין", "בה", "עניי", "עירן"]
def paragraph24 : List String := ["תניא", "נמי", "הכי", "בני", "העיר", "שהלכו", "לעיר", "אחרת", "ופסקו", "עליהן", "צדקה", "נותנין", "וכשהן", "באין", "מביאין", "אותה", "עמהן", "ויחיד", "שהלך", "לעיר", "אחרת", "ופסקו", "עליו", "צדקה", "תנתן", "לעניי", "אותה", "העיר"]

def words : List String := paragraph23 ++ paragraph24
abbrev bringsBack (group returning : Bool) := group && returning

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 5 = ["וכשהן", "באין", "מביאין", "אותה", "עמהן"]) ∧
    (bringsBack true true = true ∧ bringsBack g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 40).take 4 = ["ויחיד", "שהלך", "לעיר", "אחרת"]) ∧
    (bringsBack false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CharityAssessedAwayFromHome
