import VerifiedTalmud.Catalog
/-! 22b:18–19. The flags mark that the father could marry the mother and that the woman is the man’s sister. A sister from a maidservant or a gentile woman is excluded, since the father has no marriage with her mother. The flags mark Rava’s rule and that the sister was born of rape. Rava showed that a daughter from a woman one raped is forbidden as one’s own, so the verse cannot exclude her. -/
namespace Talmud.SisterFromAMaidservant
open Catalog

def paragraph18 : List String := ["ור'", "יוסי", "בר'", "יהודה", "האי", "בת", "אשת", "אביך", "מאי", "עביד", "ליה", "מיבעי", "ליה", "מי", "שיש", "לו", "אישות", "לאביך", "בה", "פרט", "לאחותו", "משפחה", "ועובדת", "כוכבים", "שאין", "אישות", "לאביך", "בה"]
def paragraph19 : List String := ["ואימא", "פרט", "לאחותו", "מאנוסה", "ההיא", "לא", "מצית", "אמרת", "מדרבא"]

def words : List String := paragraph18 ++ paragraph19
abbrev covered (fatherMarriageBond sister : Bool) : Bool := sister && fatherMarriageBond
abbrev rapeExcluded (ravaRule fromRape : Bool) : Bool := fromRape && !ravaRule

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 0).take 5 = ["ור'", "יוסי", "בר'", "יהודה", "האי"]) else
  if p = «rava» then decide ((words.drop 33).take 4 = ["לא", "מצית", "אמרת", "מדרבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 9 = ["פרט", "לאחותו", "משפחה", "ועובדת", "כוכבים", "שאין", "אישות", "לאביך", "בה"]) ∧
    (covered true true = true ∧ covered false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 32).take 5 = ["ההיא", "לא", "מצית", "אמרת", "מדרבא"]) ∧
    (rapeExcluded true r = false ∧ rapeExcluded false true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SisterFromAMaidservant
