import VerifiedTalmud.Catalog
/-! 132a:15–16. Rabbi Eliezer from the word “mother”; the Rabbis from “from those who slaughter the slaughter”. Plain Rabbi Eliezer is Rabbi Eliezer ben Hyrcanus. He uses it for Rava’s rule that the priest’s claim to the gifts is against the butcher; the flags mark that a butcher slaughtered and that the owner is present. -/
namespace Talmud.ClaimIsAgainstTheButcher
open Catalog

def paragraph15 : List String := ["ורבי", "אליעזר", "האי", "אם", "למה", "לי", "מיבעי", "ליה", "לחלק", "ורבנן", "לחלק", "מנא", "להו", "נפקא", "להו", "(דברים", "יח,", "ג)", "מאת", "זובחי", "הזבח"]
def paragraph16 : List String := ["ור'", "אליעזר", "האי", "מאת", "זובחי", "הזבח", "מאי", "עביד", "ליה", "מבעי", "ליה", "לכדרבא", "דאמר", "רבא", "הדין", "עם", "הטבח:"]

def words : List String := paragraph15 ++ paragraph16
abbrev divideSource (eliezerView : Bool) (verseFree : Bool) : String := if eliezerView && verseFree then "mother" else "those who slaughter"
abbrev claimAgainst (butcherSlaughtered ownerPresent : Bool) : String := if butcherSlaughtered then "butcher" else if ownerPresent then "owner" else "none"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 21).take 2 = ["ור'", "אליעזר"]) else
  if p = «rava» then decide ((words.drop 34).take 1 = ["רבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 6 = ["ורבנן", "לחלק", "מנא", "להו", "נפקא", "להו"]) ∧
    (divideSource true true = "mother" ∧ divideSource false v = "those who slaughter") := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rava» = true ∧
     (words.drop 33).take 5 = ["דאמר", "רבא", "הדין", "עם", "הטבח:"]) ∧
    (claimAgainst true o = "butcher" ∧ claimAgainst false true = "owner") := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ClaimIsAgainstTheButcher
