import VerifiedTalmud.Catalog
/-! 53a:14–15. Model the suggested response of Reish Lakish. Only the effect of a second suitor’s betrothal is tested. Count levirs first and widows second. The final clause exchanges the roles of the two counts, illustrating the parallel arrangement. -/
namespace Talmud.LakishAndTheThreeLevirateConfigurations
open Catalog

def paragraph14 : List String := ["אמר", "לך", "ר\"ל", "וליטעמיך", "סיפא", "דקתני", "בעל", "ועשה", "מאמר", "איצטריך", "לאשמועינן", "דאין", "קדושין", "תופסין", "באשת", "איש"]
def paragraph15 : List String := ["אלא", "איידי", "דתנא", "התרת", "יבם", "אחד", "ויבמה", "אחת", "תנא", "נמי", "שתי", "יבמות", "ויבם", "אחד", "ואיידי", "דתנא", "שתי", "יבמות", "ויבם", "אחד", "תנא", "נמי", "שתי", "יבמין", "ויבמה", "אחת:"]

def words : List String := paragraph14 ++ paragraph15
abbrev respondent := «rabbi-shimon-b-lakish»
abbrev configurations : List (Nat × Nat) := [(1,1),(1,2),(2,1)]
abbrev secondEffective (married betrothal : Bool) := !married && betrothal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 4 = ["אמר", "לך", "ר\"ל", "וליטעמיך"] ∧
     (words.drop 6).take 3 = ["בעל", "ועשה", "מאמר"] ∧
     (words.drop 11).take 5 = ["דאין", "קדושין", "תופסין", "באשת", "איש"]) ∧
    (respondent = «rabbi-shimon-b-lakish» ∧ secondEffective true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 20).take 4 = ["יבם", "אחד", "ויבמה", "אחת"] ∧
     (words.drop 26).take 4 = ["שתי", "יבמות", "ויבם", "אחד"] ∧
     (words.drop 38).take 4 = ["שתי", "יבמין", "ויבמה", "אחת:"]) ∧
    (configurations.Nodup ∧ (configurations.drop 1).map Prod.swap = (configurations.drop 1).reverse) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LakishAndTheThreeLevirateConfigurations
