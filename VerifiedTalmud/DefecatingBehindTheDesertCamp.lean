import VerifiedTalmud.Catalog
/-! 55b:16–17. The first flag says the place is in front of the camp, the second that it is to its side. Only behind the camp was permitted. The first flag says the camp is that of the desert banners, the second that it encamped by the command of the Lord. Such a camp counts as a fixed settlement, so its length proves nothing about the Shabbat limit. -/
namespace Talmud.DefecatingBehindTheDesertCamp
open Catalog

def paragraph16 : List String := ["ותניא", "כשהן", "נפנין", "אין", "נפנין", "לא", "לפניהם", "ולא", "לצדיהן", "אלא", "לאחריהן"]
def paragraph17 : List String := ["אמר", "ליה", "רבא", "דגלי", "מדבר", "קאמרת", "כיון", "דכתיב", "בהו", "(במדבר", "ט,", "כ)", "על", "פי", "ה'", "יחנו", "ועל", "פי", "ה'", "יסעו", "כמאן", "דקביע", "להו", "דמי"]

def words : List String := paragraph16 ++ paragraph17
abbrev mayRelieveThere (front side : Bool) : Bool := !front && !side
abbrev campCountsAsFixed (desertBanners byDivineCommand : Bool) : Bool := desertBanners && byDivineCommand

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 8 = ["אין", "נפנין", "לא", "לפניהם", "ולא", "לצדיהן", "אלא", "לאחריהן"]) ∧
    (mayRelieveThere a b = true ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 23).take 12 = ["על", "פי", "ה'", "יחנו", "ועל", "פי", "ה'", "יסעו", "כמאן", "דקביע", "להו", "דמי"]) ∧
    (campCountsAsFixed true true = true ∧ campCountsAsFixed true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DefecatingBehindTheDesertCamp
