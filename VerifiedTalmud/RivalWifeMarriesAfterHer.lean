import VerifiedTalmud.Catalog
/-! 120a:4–5. In his own view one rival wife may testify for another even before she marries; the Rabbis should at least agree when she has married, since she would not ruin herself. The first flag is Rabbi Elazar’s own view; the second that the testifier has married. Plain Rabbi Elazar in this tannaitic dispute is not identified with a catalog entry. Read: since she was permitted and has married, her rival is permitted too. The first flag is that she was permitted; the second that she has married. -/
namespace Talmud.RivalWifeMarriesAfterHer
open Catalog

def paragraph4 : List String := ["רבי", "אלעזר", "לדבריהם", "קאמר", "להו", "לדידי", "צרה", "מעידה", "לחברתה", "ואף", "על", "גב", "דלא", "אינסיב", "מנסבינן", "לה", "אלא", "לדידכו", "אודו", "לי", "מיהת", "דהיכא", "דאינסיב", "מנסבינן", "לה", "משום", "דהיא", "לא", "מקלקלא", "נפשה", "ורבנן", "(שופטים", "טז,", "ל)", "תמות", "נפשי", "עם", "פלשתים", "הוא", "דקעבדה"]
def paragraph5 : List String := ["ת\"ש", "האשה", "שהלכה", "היא", "ובעלה", "למדינת", "הים", "ובאה", "ואמרה", "מת", "בעלי", "תנשא", "ותטול", "כתובתה", "וצרתה", "אסורה", "ר'", "אלעזר", "אומר", "הואיל", "והותרה", "היא", "הותרה", "נמי", "צרתה", "אימא", "הואיל", "והותרה", "ונשאת"]

def words : List String := paragraph4 ++ paragraph5
abbrev rivalMayMarry (ownView testifierMarried : Bool) : Bool := ownView || testifierMarried
abbrev permittedRival (permitted married : Bool) : Bool := permitted && married

theorem textualCase (m : Bool) :
    ((words.drop 5).take 4 = ["לדידי", "צרה", "מעידה", "לחברתה"]) ∧
    (rivalMayMarry true m = true ∧ rivalMayMarry false true = true ∧ rivalMayMarry false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (p : Bool) :
    ((words.drop 65).take 4 = ["אימא", "הואיל", "והותרה", "ונשאת"]) ∧
    (permittedRival true true = true ∧ permittedRival p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RivalWifeMarriesAfterHer
