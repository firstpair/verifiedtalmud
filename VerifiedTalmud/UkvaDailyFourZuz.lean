import VerifiedTalmud.Catalog
/-! 67b:12. Assume the same four zuz on each of d days. At least one day of giving has occurred before the poor man seeks his benefactor. -/
namespace Talmud.UkvaDailyFourZuz
open Catalog

def words : List String := ["מר", "עוקבא", "הוה", "עניא", "בשיבבותיה", "דהוה", "רגיל", "כל", "יומא", "דשדי", "ליה", "ארבעה", "זוזי", "בצינורא", "דדשא", "יום", "אחד", "אמר", "איזיל", "איחזי", "מאן", "קעביד", "בי", "ההוא", "טיבותא", "ההוא", "יומא", "נגהא", "ליה", "למר", "עוקבא", "לבי", "מדרשא", "אתיא", "דביתהו", "בהדיה"]

def inPassage (p : Person) : Bool :=
  if p = «mar-ukva» then decide ((words.drop 1).take 1 = ["עוקבא"]) else
  false

theorem textualCase (z t d : Nat) :
    (inPassage «mar-ukva» = true ∧
     (words.drop 5).take 10 = ["דהוה", "רגיל", "כל", "יומא", "דשדי", "ליה", "ארבעה", "זוזי", "בצינורא", "דדשא"]) ∧
    (z = 4 → t = d*z → t = 4*d) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2
  subst h1
  omega

theorem consequence (d : Nat) :
    (inPassage «mar-ukva» = true ∧
     (words.drop 15).take 10 = ["יום", "אחד", "אמר", "איזיל", "איחזי", "מאן", "קעביד", "בי", "ההוא", "טיבותא"]) ∧
    (1 ≤ d → 4 ≤ 4*d) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.UkvaDailyFourZuz
