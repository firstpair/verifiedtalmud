import VerifiedTalmud.Catalog
/-! 26b:5–6. The flags record that the baraita requires the handful back in the right hand and that the view under test allows either hand. The flags record that he follows the tanna who taught about the burning and that this teaching is read disjunctively. -/
namespace Talmud.HandfulInTheLeftHand
open Catalog

def paragraph5 : List String := ["לרבי", "יהודה", "בריה", "דרבי", "חייא", "מסייעא", "לי'", "לרבי", "ינאי", "לימא", "תיהוי", "תיובתא"]
def paragraph6 : List String := ["אמר", "לך", "רבי", "ינאי", "אנא", "דאמרי", "כתנא", "דהקטר", "ולאו", "לצדדים", "קתני:"]

def words : List String := paragraph5 ++ paragraph6
abbrev refuted (baraitaRequiresRightHand viewAllowsEitherHand : Bool) := baraitaRequiresRightHand && viewAllowsEitherHand
abbrev stands (followsTannaOfBurning readDisjunctively : Bool) := followsTannaOfBurning && !readDisjunctively

def inPassage (p : Person) : Bool :=
  if p = «yehudah-b-hiyya» then decide ((words.drop 1).take 4 = ["יהודה", "בריה", "דרבי", "חייא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 7).take 2 = ["לרבי", "ינאי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «yehudah-b-hiyya» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 9).take 3 = ["לימא", "תיהוי", "תיובתא"]) ∧
    (refuted true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (f d : Bool) :
    (inPassage «yehudah-b-hiyya» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 16).take 6 = ["אנא", "דאמרי", "כתנא", "דהקטר", "ולאו", "לצדדים"]) ∧
    (stands f d = true ↔ f = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

end Talmud.HandfulInTheLeftHand
