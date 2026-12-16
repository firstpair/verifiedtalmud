import VerifiedTalmud.Catalog
/-! 11b:7. The baraita includes national need even for a commander like Joab son of Zeruiah. This is an illustration, without claiming Joab actually underwent this exile. The repeated word there assigns all three to the same city in the stated case. -/
namespace Talmud.EvenTheCommanderRemainsInRefuge
open Catalog

def words : List String := ["ואינו", "יוצא", "לא", "לעדות", "מצוה", "ולא", "לעדות", "ממון", "ולא", "לעדות", "נפשות", "ואפי'", "ישראל", "צריכים", "לו", "ואפי'", "שר", "צבא", "ישראל", "כיואב", "בן", "צרויה", "אינו", "יוצא", "משם", "לעולם", "שנאמר", "(במדבר", "לה,", "כה)", "אשר", "נס", "שמה", "שם", "תהא", "דירתו", "שם", "תהא", "מיתתו", "שם", "תהא", "קבורתו"]

abbrev reasons686 := ["mitzva","money","capital","national need"]
abbrev places686 (city : Nat) := [city,city,city]

def inPassage (p : Person) : Bool :=
  if p = «yoav» then decide ((words.drop 19).take 1 = ["כיואב"]) else
  if p = «zeruiah» then decide ((words.drop 21).take 1 = ["צרויה"]) else
  false

theorem textualCase  :
    (inPassage «yoav» = true ∧
     inPassage «zeruiah» = true ∧
     (words.drop 0).take 22 = ["ואינו", "יוצא", "לא", "לעדות", "מצוה", "ולא", "לעדות", "ממון", "ולא", "לעדות", "נפשות", "ואפי'", "ישראל", "צריכים", "לו", "ואפי'", "שר", "צבא", "ישראל", "כיואב", "בן", "צרויה"]) ∧
    (reasons686.length = 4 ∧ reasons686.drop 3 = ["national need"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Nat) :
    (inPassage «yoav» = true ∧
     inPassage «zeruiah» = true ∧
     (words.drop 33).take 9 = ["שם", "תהא", "דירתו", "שם", "תהא", "מיתתו", "שם", "תהא", "קבורתו"]) ∧
    ((places686 c)[0]? = (places686 c)[1]? ∧ (places686 c)[1]? = (places686 c)[2]?) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,rfl⟩

end Talmud.EvenTheCommanderRemainsInRefuge
