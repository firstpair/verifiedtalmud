import VerifiedTalmud.Catalog
/-! 53a:8–10. The variables count the Jews and the gentiles of the city. A gentile majority bars the blessing. The second clause, majority Jews, was phrased only to mirror the first; by right he recites the blessing over an even split. -/
namespace Talmud.FireSeenOutsideTheCity
open Catalog

def paragraph8 : List String := ["ת\"ר", "היה", "מהלך", "חוץ", "לכרך", "וראה", "אור", "אם", "רוב", "נכרים", "אינו", "מברך", "אם", "רוב", "ישראל", "מברך"]
def paragraph9 : List String := ["הא", "גופא", "קשיא", "אמרת", "אם", "רוב", "נכרים", "אינו", "מברך", "הא", "מחצה", "על", "מחצה", "מברך", "והדר", "תני", "אם", "רוב", "ישראל", "מברך", "הא", "מחצה", "על", "מחצה", "אינו", "מברך"]
def paragraph10 : List String := ["בדין", "הוא", "דאפי'", "מחצה", "על", "מחצה", "נמי", "מברך", "ואיידי", "(דתנ')", "רישא", "רוב", "נכרים", "תנא", "סיפא", "רוב", "ישראל:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev mayBless (jews gentiles : Nat) : Prop := gentiles ≤ jews

theorem textualCase (j g : Nat) :
    ((words.drop 7).take 5 = ["אם", "רוב", "נכרים", "אינו", "מברך"]) ∧
    (j < g → ¬ mayBless j g) := by
  refine ⟨by decide, ?_⟩
  unfold mayBless
  omega

theorem consequence (j g : Nat) :
    ((words.drop 45).take 5 = ["מחצה", "על", "מחצה", "נמי", "מברך"]) ∧
    (j = g → mayBless j g) := by
  refine ⟨by decide, ?_⟩
  unfold mayBless
  omega

end Talmud.FireSeenOutsideTheCity
