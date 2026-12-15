import VerifiedTalmud.Catalog
/-! 27a:5–6. The flags mark that the levirate bond is substantial and that he performed ḥalitza with the sisters. Only with both would the rivals be exempt; the Gemara first says Shmuel holds there is no bond. The flags mark that the ruling was given according to the view that there is no bond and that Shmuel himself holds there is one. Both hold together: he stated it on the other view. -/
namespace Talmud.ShmuelOnTheLevirateBond
open Catalog

def paragraph5 : List String := ["מאי", "שנא", "לאחיות", "דלא", "נפטרו", "צרות", "דהויא", "לו", "אחות", "אשה", "בזיקה", "חלץ", "לצרות", "נמי", "לא", "ליפטרו", "אחיות", "דהויא", "להו", "צרות", "אחות", "אשה", "בזיקה", "קסבר", "שמואל", "אין", "זיקה"]
def paragraph6 : List String := ["והא", "אמר", "שמואל", "יש", "זיקה", "לדברי", "האומר", "אין", "זיקה", "קאמר"]

def words : List String := paragraph5 ++ paragraph6
abbrev sistersExemptRivals (bondSubstantial halitzaWithSisters : Bool) : Bool := bondSubstantial && halitzaWithSisters
abbrev rulingOnOthersView (rulesForNoBond ownViewBond : Bool) : Bool := rulesForNoBond && ownViewBond

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 24).take 1 = ["שמואל"]) else
  false

theorem textualCase (b h : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 4 = ["קסבר", "שמואל", "אין", "זיקה"]) ∧
    (sistersExemptRivals b h = true ↔ b = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases h <;> decide

theorem consequence (r o : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 5 = ["לדברי", "האומר", "אין", "זיקה", "קאמר"]) ∧
    (rulingOnOthersView r o = true ↔ r = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> decide

end Talmud.ShmuelOnTheLevirateBond
