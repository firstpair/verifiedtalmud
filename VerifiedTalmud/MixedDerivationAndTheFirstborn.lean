import VerifiedTalmud.Catalog
/-! 57a:16–18. Follow the aligned attribution. Rabbi Yishmael counts a mixed derivation as juxtaposition, while Rabbi Akiva allows the independent component to distinguish it. Test only the bar to a further juxtaposition. The plural flesh argument precedes the explanation. Both models bar a second juxtaposition from a purely borrowed rule and agree when nothing was borrowed. -/
namespace Talmud.MixedDerivationAndTheFirstborn
open Catalog

def paragraph16 : List String := ["ור\"ע", "יליף", "ליה", "מבשרם", "חד", "תם", "וחד", "בעל", "מום", "ור'", "ישמעאל", "מבשרם", "דהנך", "בכורות", "קאמר"]
def paragraph17 : List String := ["במאי", "קמיפלגי", "מ\"ס", "הימנו", "ודבר", "אחר", "הוי", "היקש", "ומ\"ס", "לא", "הוי", "היקש"]
def paragraph18 : List String := ["בשלמא", "למ\"ד", "לא", "הוי", "היקש", "היינו", "דכתיב", "(ויקרא", "טז,", "טז)", "וכן", "יעשה", "לאהל", "מועד"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev blocked (teacher : Person) (borrowed independent : Bool) := borrowed && (!independent || decide (teacher = «rabbi-yishmael-b-elisha»))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 1 = ["ור\"ע"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 9).take 2 = ["ור'", "ישמעאל"]) else
  false

theorem textualCase (b i : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 17).take 10 = ["מ\"ס", "הימנו", "ודבר", "אחר", "הוי", "היקש", "ומ\"ס", "לא", "הוי", "היקש"]) ∧
    (blocked «rabbi-yishmael-b-elisha» b i ≠ blocked «rabbi-akiva» b i ↔ b = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases i <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 4 = ["ור\"ע", "יליף", "ליה", "מבשרם"] ∧
     (words.drop 9).take 6 = ["ור'", "ישמעאל", "מבשרם", "דהנך", "בכורות", "קאמר"] ∧
     (words.drop 18).take 3 = ["הימנו", "ודבר", "אחר"]) ∧
    (blocked «rabbi-yishmael-b-elisha» b false = blocked «rabbi-akiva» b false ∧ blocked «rabbi-yishmael-b-elisha» b false = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MixedDerivationAndTheFirstborn
