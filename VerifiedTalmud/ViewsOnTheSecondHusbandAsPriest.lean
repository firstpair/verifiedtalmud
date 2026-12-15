import VerifiedTalmud.Catalog
/-! 3:1:9. The first flag marks that the second man who married her within the thirty days is a Cohen, the second that she is held by the second. The opinion that she eats refers to a second man who is a Cohen. The flags are as before. The opinion that she may not eat refers to a second man who is not a Cohen. The Jerusalem Talmud’s Rebbi Hila (רבי הילא) is rabbi-ila-jerusalem. -/
namespace Talmud.ViewsOnTheSecondHusbandAsPriest
open Catalog

def words : List String := ["בַּת", "כֹּהֵן", "לְיִשְׂרָאֵל", "תֹּאכַל", "בַּתְּרוּמָה.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "לֹא", "תֹאכַל", "בַּתְּרוּמָה.", "אָמַר", "רִבִּי", "הִילָא.", "מָאן", "דְּאָמַר.", "תֹּאכַל", "בַּתְּרוּמָה.", "כְּשֶׁהַשֵּׁינִי", "כֹהֵן.", "וּמָאן", "דְּאָמַר.", "לֹא", "תֹאכַל", "בַּתְּרוּמָה.", "בְּשֶׁאֵין", "הַשֵּׁינִי", "כֹהֵן."]

abbrev eatsTeruma (secondCohen heldBySecond : Bool) : Bool := !heldBySecond || secondCohen

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 12).take 2 = ["רִבִּי", "הִילָא."]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 18).take 2 = ["כְּשֶׁהַשֵּׁינִי", "כֹהֵן."]) ∧
    (eatsTeruma true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 25).take 3 = ["בְּשֶׁאֵין", "הַשֵּׁינִי", "כֹהֵן."]) ∧
    (eatsTeruma false true = false ∧ eatsTeruma s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ViewsOnTheSecondHusbandAsPriest
