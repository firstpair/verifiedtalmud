import VerifiedTalmud.Catalog
/-! 8a:13–16. The flags mark a rival wife and a forbidden relative. Rabbi reads the doubled “and he shall take her” and “perform levirate marriage with her” to forbid both. The flags mark a case of levirate duty and that the woman is a forbidden relative’s rival. On the final reading she is forbidden only where levirate marriage would apply; otherwise she is permitted. -/
namespace Talmud.TwoVersesForTheRivalWife
open Catalog

def paragraph13 : List String := ["ת\"ש", "רבי", "אומר", "(דברים", "כה,", "ה)", "ולקח", "ולקחה", "(דברים", "כה,", "ה)", "ויבם", "ויבמה", "לאסור", "צרות", "ועריות"]
def paragraph14 : List String := ["אימא", "לאסור", "צרות", "של", "עריות", "והא", "תרי", "קראי", "קנסיב", "ליה", "מאי", "לאו", "חד", "לערוה", "וחד", "לצרה"]
def paragraph15 : List String := ["לא", "אידי", "ואידי", "לצרה", "חד", "למיסר", "צרה", "במקום", "מצוה", "וחד", "למישרי", "צרה", "שלא", "במקום", "מצוה"]
def paragraph16 : List String := ["מאי", "טעמא", "ויבם", "ויבמה", "במקום", "ייבום", "הוא", "דאסירא", "צרה", "שלא", "במקום", "ייבום", "שריא", "צרה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev forbiddenByRabbi (rival forbiddenRelative : Bool) : Bool := rival || forbiddenRelative
abbrev rivalForbidden (placeOfYibbum relativesRival : Bool) : Bool := placeOfYibbum && relativesRival

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 3 = ["רבי", "אומר", "(דברים"]) else
  false

theorem textualCase (r e : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 11).take 5 = ["ויבם", "ויבמה", "לאסור", "צרות", "ועריות"]) ∧
    (forbiddenByRabbi true e = true ∧ forbiddenByRabbi r true = true ∧ forbiddenByRabbi false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases e <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 51).take 5 = ["במקום", "ייבום", "הוא", "דאסירא", "צרה"]) ∧
    (rivalForbidden true true = true ∧ rivalForbidden false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoVersesForTheRivalWife
