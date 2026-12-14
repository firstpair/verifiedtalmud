import VerifiedTalmud.Catalog
/-! 96b:15. Rav Naḥman asked Rabbi Yitzḥak. The first flag marks the Messiah, the second the verse about raising the fallen booth of David, which Rav Naḥman cites. -/
namespace Talmud.SonOfTheFallen
open Catalog

def words : List String := ["אמר", "ליה", "רב", "נחמן", "לרבי", "יצחק", "מי", "שמיע", "לך", "אימת", "אתי", "בר", "נפלי", "אמר", "ליה", "מאן", "בר", "נפלי", "א\"ל", "משיח", "משיח", "בר", "נפלי", "קרית", "ליה", "א\"ל", "אין", "דכתיב", "(עמוס", "ט,", "יא)", "ביום", "ההוא", "אקים"]

abbrev askedBy (p : Person) : Option Person := if p = «rav-nachman-b-yaakov» then some «rabbi-yitzhak» else none
abbrev called (messiah fallenSukka : Bool) : Bool := messiah && fallenSukka

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["רב", "נחמן"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 4).take 2 = ["לרבי", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 6 = ["אמר", "ליה", "רב", "נחמן", "לרבי", "יצחק"]) ∧
    (askedBy «rav-nachman-b-yaakov» = some «rabbi-yitzhak») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 20).take 5 = ["משיח", "בר", "נפלי", "קרית", "ליה"]) ∧
    (called true true = true ∧ called false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SonOfTheFallen
