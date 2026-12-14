import VerifiedTalmud.Catalog
/-! 84b:12–13. The first flag marks a warning addressed to the man, the second one addressed to the woman. Rav Yehuda in the name of Rav: fit priests’ daughters were not warned, so only the man’s warning can be violated. The mishna’s “fit” woman may be an Israelite, fit to enter the congregation, so it proves nothing about priests’ daughters. The flags mark an Israelite woman and a mamzeret. -/
namespace Talmud.FitDaughtersNotWarned
open Catalog

def paragraph12 : List String := ["גופא", "אמר", "רב", "יהודה", "אמר", "רב", "לא", "הוזהרו", "כשרות", "להנשא", "לפסולין", "לימא", "מסייע", "ליה", "חלל", "שנשא", "כשרה", "מאי", "לאו", "כהנת", "[הראויה", "לו]", "ומאי", "כשרה", "כשרה", "לכהונה"]
def paragraph13 : List String := ["לא", "ישראלית", "ומאי", "כשרה", "כשרה", "לקהל"]

def words : List String := paragraph12 ++ paragraph13
abbrev violation (manWarned womanWarned : Bool) := manWarned || womanWarned
abbrev ravRule (manDisqualified : Bool) := violation manDisqualified false
abbrev fitForCommunity (israelite mamzeret : Bool) := israelite && !mamzeret

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 3).take 4 = ["יהודה", "אמר", "רב", "לא"]) else
  false

theorem textualCase (m w : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 5 = ["לא", "הוזהרו", "כשרות", "להנשא", "לפסולין"]) ∧
    (ravRule m = m ∧ violation false w = w) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 26).take 6 = ["לא", "ישראלית", "ומאי", "כשרה", "כשרה", "לקהל"]) ∧
    (fitForCommunity true m = !m ∧ fitForCommunity false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FitDaughtersNotWarned
