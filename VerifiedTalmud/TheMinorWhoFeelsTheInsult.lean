import VerifiedTalmud.Catalog
/-! 86b:13–14. Rav Pappa points to a child who responds to humiliation. Compare the personal test in the first coordinate with the family test in the second. The baraita attributed to Rebbi distinguishes children by their own response. The family explanation would instead use the family’s response. -/
namespace Talmud.TheMinorWhoFeelsTheInsult
open Catalog

def paragraph13 : List String := ["מ\"מ", "ניפשוט", "מינה", "דמשום", "בושת", "משפחה", "דאי", "משום", "כיסופא", "קטן", "בר", "כיסופא", "הוא", "אמר", "רב", "פפא", "אין", "דמיכלמו", "ליה", "ומיכלם"]
def paragraph14 : List String := ["והתניא", "ר'", "אומר", "חרש", "יש", "לו", "בושת", "שוטה", "אין", "לו", "בושת", "קטן", "פעמים", "יש", "לו", "פעמים", "אין", "לו", "הא", "דמיכלמו", "ליה", "ומיכלם", "הא", "דמיכלמו", "ליה", "ולא", "מיכלם:"]

def words : List String := paragraph13 ++ paragraph14
abbrev personal112 (feels family : Bool) := (feels, family)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 14).take 2 = ["רב", "פפא"]) else
  if p = «rabi» then decide ((words.drop 21).take 2 = ["ר'", "אומר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 13).take 7 = ["אמר", "רב", "פפא", "אין", "דמיכלמו", "ליה", "ומיכלם"] ∧
     (words.drop 31).take 7 = ["קטן", "פעמים", "יש", "לו", "פעמים", "אין", "לו"]) ∧
    ((personal112 true f).1 = true ∧ (personal112 false f).1 = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 38).take 9 = ["הא", "דמיכלמו", "ליה", "ומיכלם", "הא", "דמיכלמו", "ליה", "ולא", "מיכלם:"]) ∧
    ((personal112 c f).1 ≠ (personal112 c f).2 ↔ c ≠ f) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

end Talmud.TheMinorWhoFeelsTheInsult
