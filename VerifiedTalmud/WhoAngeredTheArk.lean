import VerifiedTalmud.Catalog
/-! 35b:1. Rabbi Abbahu and Rabbi Elazar disagree at 35a:23. One faults the people of Beit Shemesh for bowing while reaping. The other adds words like these addressed to the Ark. The second view says they also spoke, so it keeps the first offense. -/
namespace Talmud.WhoAngeredTheArk
open Catalog

def words : List String := ["מאן", "אמריך", "(להא)", "דאימריית", "ומאן", "אתא", "עלך", "דאיפייסת"]

def context35ap23 : List String := ["(שמואל", "א", "ו,", "יט)", "ויך", "באנשי", "בית", "שמש", "כי", "ראו", "בארון", "משום", "דראו", "ויך", "(אלהים)", "רבי", "אבהו", "ורבי", "אלעזר", "חד", "אמר", "קוצרין", "ומשתחוים", "היו", "וחד", "אמר", "מילי", "נמי", "אמור"]
abbrev first2169 (bowedWhileReaping _spoke : Bool) := bowedWhileReaping
abbrev second2169 (bowedWhileReaping spoke : Bool) := bowedWhileReaping || spoke
def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((context35ap23.drop 15).take 2 = ["רבי", "אבהו"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context35ap23.drop 17).take 2 = ["ורבי", "אלעזר"]) else
  false

theorem textualCase (b s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 4 = ["מאן", "אמריך", "(להא)", "דאימריית"]) ∧
    (second2169 b s ≠ first2169 b s ↔ b = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence (b s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 4).take 4 = ["ומאן", "אתא", "עלך", "דאיפייסת"]) ∧
    (first2169 b s = true → second2169 b s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.WhoAngeredTheArk
