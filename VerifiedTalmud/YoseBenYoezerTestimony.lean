import VerifiedTalmud.Catalog
/-! 16a:3. Count the locust and the liquids of the Temple slaughterhouse. The teaching denies impurity to liquids altogether. Its attribution is abbreviated in the text and is left unlinked. -/
namespace Talmud.YoseBenYoezerTestimony
open Catalog

def words : List String := ["וסבר", "רבי", "אלעזר", "משקין", "אית", "להו", "טומאה", "בעולם", "והתניא", "ר\"א", "אומר", "אין", "טומאה", "למשקין", "כל", "עיקר", "תדע", "שהרי", "העיד", "יוסי", "בן", "יועזר", "איש", "צרידה", "על", "איל", "קומציא", "דכי", "ועל", "משקי", "בית", "מטבחיא", "דכן"]

abbrev liquidImpure (_templeLiquid : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «yose-b-yoezer» then decide ((words.drop 19).take 5 = ["יוסי", "בן", "יועזר", "איש", "צרידה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «yose-b-yoezer» = true ∧
     (words.drop 24).take 9 = ["על", "איל", "קומציא", "דכי", "ועל", "משקי", "בית", "מטבחיא", "דכן"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «yose-b-yoezer» = true ∧
     (words.drop 11).take 5 = ["אין", "טומאה", "למשקין", "כל", "עיקר"]) ∧
    (liquidImpure a = liquidImpure b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YoseBenYoezerTestimony
