import VerifiedTalmud.Catalog
/-! 115b:7–8. The flag selects Rav Huna’s view; the number counts the diners, each at his own table. The halakha follows Rav Huna: only before the one who recites the Haggadah. -/
namespace Talmud.MatzaBeforeEveryDiner
open Catalog

def paragraph7 : List String := ["אמר", "רב", "שימי", "בר", "אשי", "מצה", "לפני", "כל", "אחד", "ואחד", "מרור", "לפני", "כל", "אחד", "ואחד", "וחרוסת", "לפני", "כל", "אחד", "ואחד", "ואין", "עוקרין", "את", "השלחן", "אלא", "לפני", "מי", "שאומר", "הגדה"]
def paragraph8 : List String := ["רב", "הונא", "אומר", "כולהו", "נמי", "לפני", "מי", "שאומר", "הגדה", "והלכתא", "כרב", "הונא"]

def words : List String := paragraph7 ++ paragraph8
abbrev tablesWithMatza (followsHuna : Bool) (diners : Nat) : Nat := if followsHuna then 1 else diners

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((words.drop 2).take 1 = ["שימי"]) else
  if p = «rav-huna» then decide ((words.drop 30).take 1 = ["הונא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 5).take 5 = ["מצה", "לפני", "כל", "אחד", "ואחד"]) ∧
    (tablesWithMatza false n = n) := by
  refine ⟨by decide, ?_⟩
  simp [tablesWithMatza]

theorem consequence (n : Nat) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 38).take 3 = ["והלכתא", "כרב", "הונא"]) ∧
    (tablesWithMatza true n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [tablesWithMatza]

end Talmud.MatzaBeforeEveryDiner
