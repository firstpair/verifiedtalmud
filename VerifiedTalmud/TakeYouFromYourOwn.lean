import VerifiedTalmud.Catalog
/-! 3b:2. Phrase 0 is “take you,” 1 “make you,” 2 “let them take to you.” On Rabbi Yoshiya’s view the first two mean from one’s own property and the third from the public. Both “take you” and “let them take to you” are from the public; “you” expresses God’s preference for Moses’ property. -/
namespace Talmud.TakeYouFromYourOwn
open Catalog

def words : List String := ["דתניא", "קח", "לך", "משלך", "ועשה", "לך", "משלך", "ויקחו", "אליך", "משל", "צבור", "דברי", "רבי", "יאשיה", "ר'", "יונתן", "אומר", "בין", "קח", "לך", "בין", "ויקחו", "אליך", "משל", "צבור", "ומה", "תלמוד", "לומר", "קח", "לך", "כביכול", "משלך", "אני", "רוצה", "יותר", "משלהם"]

abbrev fromOwnProperty (phrase : Nat) (yoshiahView : Bool) : Bool := yoshiahView && phrase ≤ 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 12).take 2 = ["רבי", "יאשיה"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 14).take 2 = ["ר'", "יונתן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 1).take 10 = ["קח", "לך", "משלך", "ועשה", "לך", "משלך", "ויקחו", "אליך", "משל", "צבור"]) ∧
    (fromOwnProperty 0 true = true ∧ fromOwnProperty 1 true = true ∧ fromOwnProperty 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 17).take 8 = ["בין", "קח", "לך", "בין", "ויקחו", "אליך", "משל", "צבור"]) ∧
    (fromOwnProperty 0 false = false ∧ fromOwnProperty 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TakeYouFromYourOwn
