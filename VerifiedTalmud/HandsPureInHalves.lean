import VerifiedTalmud.Catalog
/-! 15b:11–13. The input is the number of people washing. The mishna says a quarter-log may be used for one and even for two, so Ilfa’s dilemma cannot concern two people washing from one quarter-log. The first flag marks washing one hand in two halves, the second that moisture is still on the hand. The school of Rabbi Yannai says hands are not pure in halves; Ilfa’s dilemma is set where moisture remains, and the model leaves that case open (none). -/
namespace Talmud.HandsPureInHalves
open Catalog

def paragraph11 : List String := ["בעי", "אילפא", "ידים", "טהורות", "לחצאין", "או", "אין", "טהורות", "לחצאין", "היכי", "דמי", "אילימא", "דקא", "משו", "בי", "תרי", "מרביעית", "והא", "תנן", "מרביעית", "נוטלין", "לידים", "לאחד", "ואפי'", "לשנים"]
def paragraph12 : List String := ["ואלא", "דקא", "משי", "חדא", "חדא", "ידיה", "והתנן", "הנוטל", "ידו", "אחת", "בנטילה", "ואחת", "בשטיפה", "ידיו", "טהורות"]
def paragraph13 : List String := ["ואלא", "דקא", "משי", "פלגא", "פלגא", "דידיה", "והאמרי", "דבי", "ר'", "ינאי", "ידים", "אין", "טהורות", "לחצאין", "לא", "צריכא", "דאיכא", "משקה", "טופח"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev enoughFor (people : Nat) : Bool := decide (people ≤ 2)
abbrev pureAfter (inHalves moistureRemains : Bool) : Option Bool := if !inHalves then some true else if moistureRemains then none else some false

def inPassage (p : Person) : Bool :=
  if p = «ilfa» then decide ((words.drop 1).take 1 = ["אילפא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 49).take 1 = ["ינאי"]) else
  false

theorem textualCase  :
    (inPassage «ilfa» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 19).take 6 = ["מרביעית", "נוטלין", "לידים", "לאחד", "ואפי'", "לשנים"]) ∧
    (enoughFor 1 = true ∧ enoughFor 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «ilfa» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 46).take 8 = ["והאמרי", "דבי", "ר'", "ינאי", "ידים", "אין", "טהורות", "לחצאין"]) ∧
    (pureAfter false m = some true ∧ pureAfter true false = some false ∧ pureAfter true true = none) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.HandsPureInHalves
