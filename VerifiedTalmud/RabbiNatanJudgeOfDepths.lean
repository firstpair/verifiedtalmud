import VerifiedTalmud.Catalog
/-! 53a:15–16. The loss is counted in quarters. The owner of the innocuous ox pays one quarter and the owner of the pit three quarters, because the ox owner says: what did my partnership gain me? Each did half the damage, so the pit owner pays half and the innocuous ox owner a quarter of the loss; the remaining quarter also falls on the pit owner, since the ox owner says: I found my ox in your pit, you killed it. -/
namespace Talmud.RabbiNatanJudgeOfDepths
open Catalog

def paragraph15 : List String := ["אמר", "רבא", "רבי", "נתן", "דיינא", "הוא", "ונחית", "לעומקא", "דדינא", "לעולם", "קסבר", "האי", "כוליה", "הזיקא", "עבד", "והאי", "כוליה", "הזיקא", "עבד", "ודקא", "קשיא", "לך", "לשלם", "האי", "פלגא", "והאי", "פלגא", "משום", "דאמר", "ליה", "בעל", "השור", "לבעל", "הבור", "שותפותאי", "מאי", "אהניא", "לי"]
def paragraph16 : List String := ["איבעית", "אימא", "לעולם", "קסבר", "האי", "פלגא", "הזיקא", "עבד", "והאי", "פלגא", "הזיקא", "עבד", "ודקא", "קשיא", "לך", "בעל", "הבור", "משלם", "פלגא", "ובעל", "השור", "משלם", "רביע", "ואידך", "ריבעא", "נפסיד", "משום", "דאמר", "ליה", "בעל", "השור", "לבעל", "הבור", "אנא", "תוראי", "בבירך", "אשכחיתיה", "את", "קטלתיה", "מאי", "דאית", "לי", "לאשתלומי", "מהיאך", "משתלמנא", "מאי", "דלית", "לי", "לאשתלומי", "מהיאך", "משתלמנא", "ממך:"]

def words : List String := paragraph15 ++ paragraph16
abbrev oxOwnerPays (whole : Nat) : Nat := whole / 4
abbrev pitOwnerPays (whole : Nat) : Nat := whole - whole / 4

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אמר", "רבא", "רבי", "נתן"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 2).take 3 = ["רבי", "נתן", "דיינא"]) else
  false

theorem textualCase (whole : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 2).take 7 = ["רבי", "נתן", "דיינא", "הוא", "ונחית", "לעומקא", "דדינא"]) ∧
    (whole = 4 → oxOwnerPays whole = 1 ∧ pitOwnerPays whole = 3) := by
  refine ⟨by decide, ?_⟩
  unfold oxOwnerPays pitOwnerPays
  omega

theorem consequence (whole : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 53).take 8 = ["בעל", "הבור", "משלם", "פלגא", "ובעל", "השור", "משלם", "רביע"]) ∧
    (whole = 4 → whole / 2 + whole / 4 = pitOwnerPays whole ∧ pitOwnerPays whole + oxOwnerPays whole = whole) := by
  refine ⟨by decide, ?_⟩
  unfold pitOwnerPays oxOwnerPays
  omega

end Talmud.RabbiNatanJudgeOfDepths
