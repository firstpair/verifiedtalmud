import VerifiedTalmud.Catalog
/-! 22b:10. The flags mark testimony of divorce and of death. A death now cannot be checked at once; a divorce now can. Rav Asi is not linked: two catalog entries share the name. The flags mark testimony that he divorced her just now and her producing the bill. Show us your bill of divorce; if she cannot, the witnesses are false and she must leave the second husband. -/
namespace Talmud.ShowUsYourBillOfDivorce
open Catalog

def words : List String := ["רב", "אסי", "אמר", "כגון", "דאמרי", "עדים", "עכשיו", "מת", "עכשיו", "גירשה", "מיתה", "ליכא", "לברורה", "גירושין", "איכא", "לברורה", "דאמרינן", "לה", "אם", "איתא", "דהכי", "הוה", "אחזי", "לן", "גיטיך"]

abbrev clarifiable (divorce death : Bool) := divorce && !death
abbrev mustLeave (divorcedNow showsGet : Bool) := divorcedNow && !showsGet

theorem textualCase (d : Bool) :
    ((words.drop 10).take 6 = ["מיתה", "ליכא", "לברורה", "גירושין", "איכא", "לברורה"]) ∧
    (clarifiable true false = true ∧ clarifiable false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 22).take 3 = ["אחזי", "לן", "גיטיך"]) ∧
    (mustLeave true false = true ∧ mustLeave d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ShowUsYourBillOfDivorce
