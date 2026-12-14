import VerifiedTalmud.Catalog
/-! 30a:24–25. The proposal is rejected. In the model the exemption does not vary with court permission. The second flag marks an act done for a commandment. -/
namespace Talmud.HanukkahLampExemption
open Catalog

def paragraph24 : List String := ["והתנן", "רבי", "יהודה", "אומר", "בנר", "חנוכה", "פטור", "מפני", "שהוא", "ברשות", "מאי", "לאו", "משום", "רשות", "בית", "דין"]
def paragraph25 : List String := ["לא", "משום", "רשות", "מצוה", "דתניא", "רבי", "יהודה", "אומר", "בנר", "חנוכה", "פטור", "מפני", "שהוא", "רשות", "מצוה"]

def words : List String := paragraph24 ++ paragraph25
abbrev exempt (courtPermission mitzva : Bool) := mitzva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 6 = ["מאי", "לאו", "משום", "רשות", "בית", "דין"]) ∧
    (exempt true m = exempt false m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (c m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 5 = ["פטור", "מפני", "שהוא", "רשות", "מצוה"]) ∧
    (exempt c m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

end Talmud.HanukkahLampExemption
