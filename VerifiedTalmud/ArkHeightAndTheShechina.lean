import VerifiedTalmud.Catalog
/-! 92a:8. In handbreadths: the Ark nine and the cover one, ten in all. Moses was exceptionally tall: the Divine Presence rests only on one who is wise, strong, rich and tall. -/
namespace Talmud.ArkHeightAndTheShechina
open Catalog

def words : List String := ["ואיבעית", "אימא", "מארון", "דאמר", "מר", "ארון", "תשעה", "וכפורת", "טפח", "הרי", "כאן", "י'", "וגמירי", "דכל", "טונא", "דמידלי", "במוטות", "תילתא", "מלעיל", "ותרי", "תילתי", "מלרע", "אישתכח", "דלמעלה", "מי'", "הוה", "קאי", "וליגמר", "ממשה", "דילמא", "משה", "שאני", "דאמר", "מר", "אין", "השכינה", "שורה", "אלא", "על", "חכם", "גבור", "ועשיר", "ובעל", "קומה"]

abbrev arkHeight (ark cover : Nat) : Nat := ark + cover
abbrev shechinaRests (wise strong rich tall : Bool) := wise && strong && rich && tall

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 27).take 2 = ["וליגמר", "ממשה"]) else
  false

theorem textualCase (a c : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 5).take 6 = ["ארון", "תשעה", "וכפורת", "טפח", "הרי", "כאן"]) ∧
    (a = 9 → c = 1 → arkHeight a c = 10) := by
  refine ⟨by decide, ?_⟩
  unfold arkHeight
  omega

theorem consequence (w s r : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 34).take 10 = ["אין", "השכינה", "שורה", "אלא", "על", "חכם", "גבור", "ועשיר", "ובעל", "קומה"]) ∧
    (shechinaRests true true true true = true ∧ shechinaRests w s r false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> cases r <;> decide

end Talmud.ArkHeightAndTheShechina
