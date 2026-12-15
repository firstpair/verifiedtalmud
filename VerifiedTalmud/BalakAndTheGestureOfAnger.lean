import VerifiedTalmud.Catalog
/-! 5:2:8. The citation places Balak after the anger expression and Balaam after the preposition. Compare their exact cited positions. The concluding three words describe the hand gesture after the anger clause. The example connects the two without generalizing to every use of the hands. -/
namespace Talmud.BalakAndTheGestureOfAnger
open Catalog

def words : List String := ["וְלֹא", "מְסַפְּקִין.", "סִיפּוּק", "שֶׁהוּא", "מֵחַמָּתוֹ.", "כְּמַה", "דְאַתְּ", "אָמַר", "וַיִּחַר", "אַף", "בָּלָק", "אֶל", "בִּלְעָם", "וַיִּסְפֹּק", "אֶת", "כַּפָּיו."]

abbrev example70 := words.drop 8

def inPassage (p : Person) : Bool :=
  if p = «balaq» then decide ((words.drop 10).take 1 = ["בָּלָק"]) else
  if p = «balaam» then decide ((words.drop 12).take 1 = ["בִּלְעָם"]) else
  false

theorem textualCase  :
    (inPassage «balaq» = true ∧
     inPassage «balaam» = true ∧
     (words.drop 0).take 5 = ["וְלֹא", "מְסַפְּקִין.", "סִיפּוּק", "שֶׁהוּא", "מֵחַמָּתוֹ."] ∧
     (words.drop 8).take 5 = ["וַיִּחַר", "אַף", "בָּלָק", "אֶל", "בִּלְעָם"]) ∧
    (example70.take 5 = ["וַיִּחַר","אַף","בָּלָק","אֶל","בִּלְעָם"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «balaq» = true ∧
     inPassage «balaam» = true ∧
     (words.drop 8).take 8 = ["וַיִּחַר", "אַף", "בָּלָק", "אֶל", "בִּלְעָם", "וַיִּסְפֹּק", "אֶת", "כַּפָּיו."]) ∧
    (example70.drop 5 = ["וַיִּסְפֹּק","אֶת","כַּפָּיו."]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BalakAndTheGestureOfAnger
