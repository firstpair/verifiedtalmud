import VerifiedTalmud.Catalog
/-! 98b:8, 98b:9, 98b:10, 98b:11. Index the five unmixed brothers by family. Removing the intended husband from the release list leaves exactly four for each of the five choices. Use a different designated brother for each widow in this count. Sum the previous release lists, counting actions and making no assumption about the true matching. For any possible family of origin, the true brother either performs a release first or is the one designated for marriage. Marrying first lacks that guarantee if the families differ. Assign husbands in the order zero through four. Compare two possible assignments of the deceased to families, one matching all five and a cyclic shift matching none. Both use every family once. -/
namespace Talmud.FiveCandidatesForEachWidow
open Catalog

def paragraph8 : List String := ["מתני׳", "חמש", "נשים", "שנתערבו", "ולדותיהן", "הגדילו", "התערובות", "ונשאו", "נשים", "ומתו", "ארבעה", "חולצין", "לאחת", "ואחד", "מייבם", "אותה"]
def paragraph9 : List String := ["הוא", "ושלשה", "חולצין", "לאחת", "ואחד", "מייבם", "נמצאו", "ארבע", "חליצות", "וייבום", "לכל", "אחת", "ואחת:"]
def paragraph10 : List String := ["גמ׳", "ודוקא", "מיחלץ", "והדר", "יבומי", "אבל", "יבומי", "ברישא", "לא", "דקפגע", "ביבמה", "לשוק"]
def paragraph11 : List String := ["מאי", "הוא", "ושלשה", "חולצין", "לאחת", "דלא", "תימא", "ליבמינהו", "חד", "לכולהו", "אלא", "כל", "חד", "וחד", "מייבם", "חדא", "דלמא", "מתרמיא", "ליה", "דידיה"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11

def families : List Nat := [0,1,2,3,4]
def releaseBy (chosen : Nat) := families.filter (fun n => n != chosen)
def covered (trueBrother chosen : Nat) :=
  (releaseBy chosen).contains trueBrother || decide (trueBrother = chosen)
def successes (origin : List Nat) :=
  (families.filter (fun n => origin[n]? == some n)).length

theorem allButOne :
    ((words.drop 10).take 6 = ["ארבעה", "חולצין", "לאחת", "ואחד", "מייבם", "אותה"]) ∧
    (∀ n : Fin 5, (releaseBy n.val).length = 4 ∧ (releaseBy n.val).contains n.val = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem allFiveWomen :
    ((words.drop 22).take 7 = ["נמצאו", "ארבע", "חליצות", "וייבום", "לכל", "אחת", "ואחת:"]) ∧
    ((families.map (fun n => (releaseBy n).length)).sum = 20 ∧ families.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem whyTheOrder :
    ((words.drop 34).take 7 = ["אבל", "יבומי", "ברישא", "לא", "דקפגע", "ביבמה", "לשוק"]) ∧
    (∀ a b : Fin 5, covered a.val b.val = true ∧ ((releaseBy b.val).contains a.val = true ↔ a.val ≠ b.val)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem possibilityNotCertainty :
    ((words.drop 52).take 9 = ["כל", "חד", "וחד", "מייבם", "חדא", "דלמא", "מתרמיא", "ליה", "דידיה"]) ∧
    (successes families = 5 ∧ successes [1,2,3,4,0] = 0 ∧ [1,2,3,4,0].Nodup ∧ [1,2,3,4,0].all (fun i => families.contains i) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveCandidatesForEachWidow
