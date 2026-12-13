import VerifiedTalmud.Catalog
/-! 11b:10. Rav Huna bar Rav Yehoshua answers Rava with a clause containing only one undertaking. Measured in half shares, restating that undertaking leaves one share due. Counting the words twice would give two. For every positive undertaking the additive reading strictly increases the amount. The restatement reading proposed here preserves it. -/
namespace Talmud.RepeatingTheNaziriteUndertaking
open Catalog

def words : List String := ["א\"ל", "רב", "הונא", "בריה", "דרב", "יהושע", "לרבא", "ממאי", "דהכי", "לעולם", "אימא", "לך", "ואני", "אכוליה", "דדיבורא", "ואי", "משום", "ועלי", "מאי", "קאמר", "ועלי", "בהא", "מילתא", "דאי", "לא", "תימא", "הכי", "דקתני", "סיפא", "הרי", "עלי", "לגלח", "חצי", "נזיר", "ושמע", "חבירו", "ואמר", "ואני", "עלי", "לגלח", "חצי", "נזיר", "התם", "מי", "איכא", "תרתין", "מילי", "אלא", "מאי", "קאמר", "עלי", "בהא", "מילתא", "הכא", "נמי", "כי", "קאמר", "עלי", "בהא", "מילתא"]

def repeatOnly (amount : Nat) := amount
def additional (amount : Nat) := amount + amount

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 1).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rava» then decide ((words.drop 6).take 1 = ["לרבא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 3 = ["ואני", "אכוליה", "דדיבורא"] ∧
     (words.drop 37).take 5 = ["ואני", "עלי", "לגלח", "חצי", "נזיר"] ∧
     (words.drop 42).take 5 = ["התם", "מי", "איכא", "תרתין", "מילי"]) ∧
    (n = 1 → repeatOnly n = 1 ∧ additional n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold repeatOnly additional
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rava» = true ∧
     (words.drop 47).take 13 = ["אלא", "מאי", "קאמר", "עלי", "בהא", "מילתא", "הכא", "נמי", "כי", "קאמר", "עלי", "בהא", "מילתא"]) ∧
    (repeatOnly n < additional n ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  unfold repeatOnly additional
  omega

end Talmud.RepeatingTheNaziriteUndertaking
