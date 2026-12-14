import VerifiedTalmud.Catalog
/-! 68b:1–2. They divide equally. With an illustrative estate of 300 and three daughters, the tenth is 30 and each takes 10. “Does it enter your mind one tenth each? Rather, they take one tenth together”: the total is a tenth of the estate whatever the number of daughters. -/
namespace Talmud.DaughtersDowryTenthTogether
open Catalog

def paragraph1 : List String := ["כל", "חדא", "וחדא", "דנפשה", "שקלה", "הכי", "קאמר", "אם", "באו", "כולם", "להנשא", "כאחת", "חולקות", "בשוה"]
def paragraph2 : List String := ["מסייע", "ליה", "לרב", "מתנה", "דאמר", "רב", "מתנה", "אם", "באו", "להנשא", "כולם", "כאחת", "נוטלות", "עישור", "אחד", "עישור", "אחד", "סלקא", "דעתך", "אלא", "נוטלות", "עישור", "כאחד"]

def words : List String := paragraph1 ++ paragraph2
abbrev eachShare (estate daughters : Nat) := estate / 10 / daughters
abbrev dowryTotal (estate daughters : Nat) (together : Bool) := if together then estate / 10 else daughters * (estate / 10)

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 18).take 4 = ["דאמר", "רב", "מתנה", "אם"]) else
  false

theorem textualCase  :
    (inPassage «rav-matenah» = true ∧
     (words.drop 7).take 7 = ["אם", "באו", "כולם", "להנשא", "כאחת", "חולקות", "בשוה"]) ∧
    (eachShare 300 3 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e d : Nat) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 33).take 4 = ["אלא", "נוטלות", "עישור", "כאחד"]) ∧
    (dowryTotal e d true = e / 10) := by
  refine ⟨by decide, ?_⟩
  simp [dowryTotal]

end Talmud.DaughtersDowryTenthTogether
