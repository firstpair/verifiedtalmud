import VerifiedTalmud.Catalog
/-! 9a:12. Amounts are counted in thirds of a shekel. Rav Asi requires a third of a shekel each year, so over a number of years one gives at least that many thirds, which is a third as many shekels. The flags mark that the verse writes the plural mitzvot and that it speaks of charity. Rav Asi reads the plural “mitzvot” of charity as weighing against all of them. -/
namespace Talmud.ThirdOfAShekelYearly
open Catalog

def words : List String := ["אמר", "רב", "אסי", "לעולם", "אל", "ימנע", "אדם", "עצמו", "[מלתת]", "שלישית", "השקל", "בשנה", "שנאמר", "(נחמיה", "י,", "לג)", "והעמדנו", "עלינו", "מצות", "לתת", "עלינו", "שלישית", "השקל", "בשנה", "לעבודת", "בית", "אלהינו", "ואמר", "רב", "אסי", "שקולה", "צדקה", "כנגד", "כל", "המצות", "שנאמר", "והעמדנו", "עלינו", "מצות", "וגו'", "מצוה", "אין", "כתיב", "כאן", "אלא", "מצות"]

abbrev enough (thirdsGiven years : Nat) : Prop := years ≤ thirdsGiven
abbrev weighsAll (pluralWritten charity : Bool) : Bool := pluralWritten && charity

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 0).take 4 = ["אמר", "רב", "אסי", "לעולם"]) else
  false

theorem textualCase (t y : Nat) :
    (inPassage «rav-assi» = true ∧
     (words.drop 9).take 3 = ["שלישית", "השקל", "בשנה"]) ∧
    (enough y y ∧ (enough t y → 3 * y ≤ 3 * t)) := by
  refine ⟨by decide, ?_⟩
  unfold enough
  omega

theorem consequence (c : Bool) :
    (inPassage «rav-assi» = true ∧
     (words.drop 40).take 6 = ["מצוה", "אין", "כתיב", "כאן", "אלא", "מצות"]) ∧
    (weighsAll true true = true ∧ weighsAll false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ThirdOfAShekelYearly
