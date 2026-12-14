import VerifiedTalmud.Catalog
/-! 65b:16–17. Treat the payments for humiliation and for loss of value as two amounts in one unit. A true flag selects Rabbi Akiva’s view as the teaching is recited before Rava, who goes on to question it. -/
namespace Talmud.WifesFindDispute
open Catalog

def paragraph16 : List String := ["בושתה", "ופגמה", "איצטריכא", "ליה", "פלוגתא", "דרבי", "יהודה", "בן", "בתירא", "ורבנן:"]
def paragraph17 : List String := ["תני", "תנא", "קמיה", "דרבא", "מציאת", "האשה", "לעצמה", "רבי", "עקיבא", "אומר", "לבעלה", "אמר", "ליה", "השתא", "ומה", "העדפה"]

def words : List String := paragraph16 ++ paragraph17
abbrev toHusband (akiva : Bool) := akiva

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 12).take 2 = ["קמיה", "דרבא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 18).take 1 = ["עקיבא"]) else
  false

theorem textualCase (b p t : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 2 = ["בושתה", "ופגמה"]) ∧
    (b + p = t → t - b = p) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 14).take 3 = ["מציאת", "האשה", "לעצמה"] ∧
     (words.drop 17).take 4 = ["רבי", "עקיבא", "אומר", "לבעלה"]) ∧
    (toHusband a ≠ toHusband b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WifesFindDispute
