import VerifiedTalmud.Catalog
/-! 119b:14–15. The first tanna forbids it; Rabbi Elazar permits them, since they were permitted to the yevamin. The first flag marks Rabbi Elazar’s view, the second that they entered levirate marriage. The Tanna Rabbi Elazar is left unnamed here. Either a rival wife may testify for her fellow, or a woman does not ruin herself; either reason alone would support the ruling, which is why Rava asks which one it is. -/
namespace Talmud.RivalWifeOrSelfHarm
open Catalog

def paragraph14 : List String := ["נתייבמו", "ומתו", "היבמין", "אסורין", "להנשא", "רבי", "אלעזר", "אומר", "הואיל", "והותרו", "ליבמין", "הותרו", "לכל", "אדם"]
def paragraph15 : List String := ["בעי", "רבא", "מאי", "טעמא", "דרבי", "אלעזר", "משום", "דקסבר", "צרה", "מעידה", "לחברתה", "או", "דלמא", "משום", "דהיא", "לא", "מקלקלא", "נפשה"]

def words : List String := paragraph14 ++ paragraph15
abbrev permittedAll (elazarView marriedYavam : Bool) : Bool := elazarView && marriedYavam
abbrev reliable (rivalTestifies notSelfHarm : Bool) : Bool := rivalTestifies || notSelfHarm

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 14).take 2 = ["בעי", "רבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 6 = ["הואיל", "והותרו", "ליבמין", "הותרו", "לכל", "אדם"]) ∧
    (permittedAll true true = true ∧ permittedAll false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (r s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 3 = ["צרה", "מעידה", "לחברתה"]) ∧
    (reliable true s = true ∧ reliable r true = true ∧ reliable false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.RivalWifeOrSelfHarm
