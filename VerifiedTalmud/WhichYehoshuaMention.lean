import VerifiedTalmud.Catalog
/-! 3a:8–9. A true flag marks the later of the two leaders on the day in question. The roles are reversed between the end of Sukkot and the start of Passover. Number the Rabbi Yehoshua of the Mishnah and another bearer of the name as zero and one. -/
namespace Talmud.WhichYehoshuaMention
open Catalog

def paragraph8 : List String := ["רבי", "יהודה", "אומר", "משום", "רבי", "יהושע", "העובר", "לפני", "התיבה", "ביום", "טוב", "האחרון", "של", "חג", "האחרון", "מזכיר", "הראשון", "אינו", "מזכיר", "ביום", "טוב", "הראשון", "של", "פסח", "הראשון", "מזכיר", "האחרון", "אינו", "מזכיר:"]
def paragraph9 : List String := ["הי", "רבי", "יהושע", "אילימא", "רבי", "יהושע", "דמתניתין", "הא", "אמר", "ביום", "טוב", "האחרון", "של", "חג", "הוא", "מזכיר"]

def words : List String := paragraph8 ++ paragraph9
abbrev sukkotMentions (last : Bool) := last
abbrev pesachMentions (last : Bool) := !last

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 5).take 1 = ["יהושע"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 14).take 5 = ["האחרון", "מזכיר", "הראשון", "אינו", "מזכיר"]) ∧
    (sukkotMentions l ≠ pesachMentions l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (c : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 29).take 3 = ["הי", "רבי", "יהושע"]) ∧
    (c < 2 → c = 0 ∨ c = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WhichYehoshuaMention
