import VerifiedTalmud.Catalog
/-! 85a:4–5. The flag marks a theft. Rabbi Yehuda HaNasi penalizes the thief; Rabbi Yosei son of Rabbi Yehuda penalizes the owner who delayed tithing, not the thief. The first flag marks a vow forbidding the priests, the second teruma. Teruma is fit only for priests, so once he forbids them it is worth no more than dust to him. -/
namespace Talmud.TheftOfUntithedProducePenalty
open Catalog

def paragraph4 : List String := ["אלא", "היינו", "טעמא", "דרבי", "קנסוה", "רבנן", "לגנב", "כי", "היכי", "דלא", "ליגנוב", "ורבי", "יוסי", "בר", "ר'", "יהודה", "סבר", "קנסוה", "רבנן", "לבעל", "הבית", "כי", "היכי", "דלא", "לישהי", "לטיבליה"]
def paragraph5 : List String := ["רבא", "אמר", "שאני", "תרומה", "דהיינו", "טעמא", "דיטלו", "על", "כרחו", "משום", "דתרומה", "לא", "חזיא", "אלא", "לכהנים", "וכיון", "דקא", "אתי", "למיסרא", "עלייהו", "שויא", "עפרא", "בעלמא"]

def words : List String := paragraph4 ++ paragraph5
abbrev penalizeThief (p : Person) (stole : Bool) : Bool := if p = «rabi» then stole else false
abbrev mayTake (forbadePriests isTeruma : Bool) := forbadePriests && isTeruma

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 3).take 2 = ["דרבי", "קנסוה"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 11).take 6 = ["ורבי", "יוסי", "בר", "ר'", "יהודה", "סבר"]) else
  if p = «rava» then decide ((words.drop 26).take 3 = ["רבא", "אמר", "שאני"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 7 = ["קנסוה", "רבנן", "לגנב", "כי", "היכי", "דלא", "ליגנוב"]) ∧
    (penalizeThief «rabi» s = s ∧ penalizeThief «rabbi-yose-b-yehudah» s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 46).take 3 = ["שויא", "עפרא", "בעלמא"]) ∧
    (mayTake true true = true ∧ mayTake false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheftOfUntithedProducePenalty
