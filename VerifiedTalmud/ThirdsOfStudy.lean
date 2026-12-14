import VerifiedTalmud.Catalog
/-! 30a:9. The chain is recorded as the paragraph states it. Let p be one part and y the whole. The word is read as “divide into three.” -/
namespace Talmud.ThirdsOfStudy
open Catalog

def words : List String := ["אמר", "רב", "ספרא", "משום", "ר'", "יהושע", "בן", "חנניא", "מאי", "דכתיב", "(דברים", "ו,", "ז)", "ושננתם", "לבניך", "אל", "תקרי", "ושננתם", "אלא", "ושלשתם"]

abbrev inNameOf (p : Person) : Option Person := if p = «rav-safra» then some «rabbi-yehoshua-b-hananyah» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 1).take 2 = ["רב", "ספרא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 5).take 3 = ["יהושע", "בן", "חנניא"]) else
  false

theorem textualCase  :
    (inPassage «rav-safra» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 4 = ["אמר", "רב", "ספרא", "משום"]) ∧
    (inNameOf «rav-safra» = some «rabbi-yehoshua-b-hananyah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y p : Nat) :
    (inPassage «rav-safra» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 15).take 5 = ["אל", "תקרי", "ושננתם", "אלא", "ושלשתם"]) ∧
    (y = 3 * p → p + p + p = y) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThirdsOfStudy
