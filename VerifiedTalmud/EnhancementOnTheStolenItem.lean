import VerifiedTalmud.Catalog
/-! 95b:5–7. The first flag selects Rabbi Yehuda’s view; Rabbi Shimon gives it to the robber. Let e be the enhancement and h the half the robber takes according to Rabbi Shimon. Rabbi Yehuda gives him all of e. -/
namespace Talmud.EnhancementOnTheStolenItem
open Catalog

def paragraph5 : List String := ["רבי", "יהודה", "אומר", "גזילה", "חוזרת", "בעיניה", "ר\"ש", "אומר", "רואין", "אותה", "כאילו", "היא", "שומא", "אצלו", "בכסף", "מאי", "בינייהו"]
def paragraph6 : List String := ["אמר", "רב", "זביד", "בשבח", "שעל", "גבי", "גזילה", "קמיפלגי", "ר'", "יהודה", "סבר", "דנגזל", "הוי", "ור\"ש", "סבר", "דגזלן", "הוי"]
def paragraph7 : List String := ["רב", "פפא", "אמר", "דכ\"ע", "שבח", "שעל", "גבי", "גזילה", "דגזלן", "הוי", "והכא", "למחצה", "לשליש", "ולרביע", "קמיפלגי", "רבי", "יהודה", "סבר", "שבח", "שעל", "גבי", "גזילה", "כוליה", "דגזלן", "הוי", "ורבי", "שמעון", "סבר", "למחצה", "לשליש", "ולרביע", "הוא", "דשקיל", "גזלן"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev toVictim (yehudaView stillOnItem : Bool) := yehudaView && stillOnItem

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 17).take 3 = ["אמר", "רב", "זביד"]) else
  if p = «rav-pappa» then decide ((words.drop 34).take 3 = ["רב", "פפא", "אמר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 4 = ["רבי", "יהודה", "אומר", "גזילה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 59).take 3 = ["ורבי", "שמעון", "סבר"]) else
  false

theorem textualCase (y s : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 5 = ["בשבח", "שעל", "גבי", "גזילה", "קמיפלגי"]) ∧
    (toVictim y s = true ↔ y = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases s <;> decide

theorem consequence (e h : Nat) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 59).take 9 = ["ורבי", "שמעון", "סבר", "למחצה", "לשליש", "ולרביע", "הוא", "דשקיל", "גזלן"]) ∧
    (e = 2 * h → 0 < h → h < e) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EnhancementOnTheStolenItem
