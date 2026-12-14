import VerifiedTalmud.Catalog
/-! 43b:4. The verse compares beauty to the olive and scent to Lebanon. The statement reported in Rav’s name draws on the second comparison. The statement is in the future. Use ordered instants. -/
namespace Talmud.YouthsLikeLebanon
open Catalog

def words : List String := ["ואמר", "רב", "זוטרא", "בר", "טוביה", "אמר", "רב", "עתידים", "בחורי", "ישראל", "שיתנו", "ריח", "טוב", "כלבנון", "שנאמר", "(הושע", "יד,", "ז)", "ילכו", "יונקותיו", "ויהי", "כזית", "הודו", "וריח", "לו", "כלבנון:"]

abbrev promised (beauty scent : Bool) := beauty && scent

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 3 = ["אמר", "רב", "עתידים"]) else
  false

theorem textualCase (b s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 10).take 4 = ["שיתנו", "ריח", "טוב", "כלבנון"]) ∧
    (promised b s = true → s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence (now later : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 7).take 3 = ["עתידים", "בחורי", "ישראל"]) ∧
    (now < later → ¬ later ≤ now) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.YouthsLikeLebanon
