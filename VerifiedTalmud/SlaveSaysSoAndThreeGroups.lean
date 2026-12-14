import VerifiedTalmud.Catalog
/-! 74a:17–20. Since the master says so, three groups of witnesses are needed. A slave says anything, since he wants to go free. The flag marks the slave’s own testimony; Rabbi Zeira then reads the clause another way. -/
namespace Talmud.SlaveSaysSoAndThreeGroups
open Catalog

def paragraph17 : List String := ["ואביי", "אמר", "לך", "בשלמא", "רישא", "לא", "סגי", "דלא", "שלש", "כיתות", "שהרי", "קתני", "הרב", "אומר", "כן"]
def paragraph18 : List String := ["אלא", "סיפא", "למה", "לי", "שלש", "כיתות", "שהרי", "העבד", "אומר", "כן"]
def paragraph19 : List String := ["עבד", "כל", "דהו", "מימר", "אמר", "דניחא", "ליה", "דניפוק", "לחירות"]
def paragraph20 : List String := ["מתקיף", "לה", "ר'", "זירא", "אימא", "סימא", "את", "עינו"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
abbrev groupsNeeded (slaveTestifies : Bool) : Nat := if slaveTestifies then 2 else 3

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["ואביי", "אמר", "לך"]) else
  if p = «rav-zera» then decide ((words.drop 37).take 3 = ["זירא", "אימא", "סימא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 5).take 10 = ["לא", "סגי", "דלא", "שלש", "כיתות", "שהרי", "קתני", "הרב", "אומר", "כן"]) ∧
    (groupsNeeded false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 25).take 5 = ["עבד", "כל", "דהו", "מימר", "אמר"]) ∧
    (groupsNeeded s = (if s then 2 else 3) ∧ groupsNeeded true = 2) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SlaveSaysSoAndThreeGroups
