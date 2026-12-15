import VerifiedTalmud.Catalog
/-! 3:7:12. Rebbi Yudan bar Pazi of Bar Delaiah stated something about it; the flags mark that a teaching was stated and that it was transmitted. No: it was stated but not transmitted. Rebbi Yudan bar Pazi of Bar Delaiah is taken as the catalog’s Rabbi Yehuda ben Pazi (JT spelling יודן). -/
namespace Talmud.ReservedSlavesUnknownTeaching
open Catalog

def words : List String := ["שִׁיֵיר", "עֲבָדִים", "תַּנָּא", "רִבִּי", "יוֹדָן", "בַּר", "פָּזִי", "דְּבַר", "דְּלָיָא", "וְלָא", "יָדְעִין", "מַה", "תַּנָּה."]

abbrev known (stated recorded : Bool) : Bool := stated && recorded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 3).take 4 = ["רִבִּי", "יוֹדָן", "בַּר", "פָּזִי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 0).take 2 = ["שִׁיֵיר", "עֲבָדִים"]) ∧
    (known true true = true ∧ known false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 9).take 4 = ["וְלָא", "יָדְעִין", "מַה", "תַּנָּה."]) ∧
    (known true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ReservedSlavesUnknownTeaching
