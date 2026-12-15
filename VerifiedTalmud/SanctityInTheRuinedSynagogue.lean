import VerifiedTalmud.Catalog
/-! 28a:22–23. Count the listed uses in order and locate both the rooftop use and the shortcut. Assume no independent change in dedication. Apply the verse’s retention of sanctity to a use covered by the list. -/
namespace Talmud.SanctityInTheRuinedSynagogue
open Catalog

def paragraph22 : List String := ["מתני׳", "ועוד", "א\"ר", "יהודה", "בית", "הכנסת", "שחרב", "אין", "מספידין", "בתוכו", "ואין", "מפשילין", "בתוכו", "חבלים", "ואין", "פורשין", "לתוכו", "מצודות", "ואין", "שוטחין", "על", "גגו", "פירות", "ואין", "עושין", "אותו", "קפנדריא"]
def paragraph23 : List String := ["שנאמר", "(ויקרא", "כו,", "לא)", "והשמותי", "את", "מקדשכם", "קדושתן", "אף", "כשהן", "שוממין"]

def words : List String := paragraph22 ++ paragraph23
abbrev mundaneUses := ["eulogy", "ropes", "nets", "roof fruit", "shortcut"]
abbrev stillSacred (dedicated ruined : Bool) := (dedicated && !ruined) || (dedicated && ruined)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["א\"ר", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 6 = ["בית", "הכנסת", "שחרב", "אין", "מספידין", "בתוכו"] ∧
     (words.drop 23).take 4 = ["ואין", "עושין", "אותו", "קפנדריא"]) ∧
    (mundaneUses.length = 5 ∧ mundaneUses.drop 3 = ["roof fruit", "shortcut"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d r listed : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 3 = ["והשמותי", "את", "מקדשכם"] ∧
     (words.drop 34).take 4 = ["קדושתן", "אף", "כשהן", "שוממין"]) ∧
    ((stillSacred d r && listed) = true ↔ d = true ∧ listed = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> cases listed <;> decide

end Talmud.SanctityInTheRuinedSynagogue
