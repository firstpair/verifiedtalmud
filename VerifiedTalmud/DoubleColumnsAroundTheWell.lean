import VerifiedTalmud.Catalog
/-! 2:2:3. The first flag marks Rabbi Jehudah’s view, the second a double post. On Rabbi Meir’s view both double and single posts serve. The flags are as above. He allows double posts but not single ones. -/
namespace Talmud.DoubleColumnsAroundTheWell
open Catalog

def words : List String := ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "מֵאִיר", "דְּיוֹמְדִין", "פְּשׁוּטִין.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוּדָה", "דִּיוֹמְדִין", "אֲבָל", "לֹא", "פְשׁוּטִין."]

abbrev validPost (yehudaView double : Bool) := double || !yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 3 = ["דְּרִבִּי", "מֵאִיר", "דְּיוֹמְדִין"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 3 = ["דְּרִבִּי", "יוּדָה", "דִּיוֹמְדִין"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "מֵאִיר", "דְּיוֹמְדִין", "פְּשׁוּטִין."]) ∧
    (validPost false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 4 = ["דִּיוֹמְדִין", "אֲבָל", "לֹא", "פְשׁוּטִין."]) ∧
    (validPost true false = false ∧ validPost true true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DoubleColumnsAroundTheWell
