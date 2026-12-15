import VerifiedTalmud.Catalog
/-! 47b:19–20. Use the passage’s explanation of the apparent contradiction as a two-stage model of the reported case. Read the cited verse as applied to household standing and hold the later assessment negative. -/
namespace Talmud.InitialAttractionAndHouseholdStanding
open Catalog

def paragraph19 : List String := ["משרבו", "מושכי", "הרוק", "רבו", "היהירים", "ונתמעטו", "התלמידים", "והתורה", "חוזרת", "על", "לומדיה", "משרבו", "היהירים", "התחילו", "בנות", "ישראל", "להנשא", "ליהירים", "שאין", "דורינו", "רואה", "אלא", "לפנים"]
def paragraph20 : List String := ["איני", "והאמר", "מר", "האי", "מאן", "דמיהר", "אפילו", "אאינשי", "ביתיה", "לא", "מיקבל", "שנאמר", "(חבקוק", "ב,", "ה)", "גבר", "יהיר", "ולא", "ינוה", "לא", "ינוה", "אפי'", "בנוה", "שלו", "מעיקרא", "קפצה", "עליה", "לסוף", "מיתזיל", "עלייהו"]

def words : List String := paragraph19 ++ paragraph20
abbrev standing (later appearance esteem : Bool) := if later then esteem else appearance

def inPassage (p : Person) : Bool :=
  if p = «habakkuk» then decide ((words.drop 35).take 1 = ["(חבקוק"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «habakkuk» = true ∧
     (words.drop 18).take 5 = ["שאין", "דורינו", "רואה", "אלא", "לפנים"] ∧
     (words.drop 47).take 3 = ["מעיקרא", "קפצה", "עליה"]) ∧
    (standing false true e = true ∧ standing true true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a : Bool) :
    (inPassage «habakkuk» = true ∧
     (words.drop 42).take 5 = ["לא", "ינוה", "אפי'", "בנוה", "שלו"] ∧
     (words.drop 50).take 3 = ["לסוף", "מיתזיל", "עלייהו"]) ∧
    (standing false a false ≠ standing true a false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.InitialAttractionAndHouseholdStanding
