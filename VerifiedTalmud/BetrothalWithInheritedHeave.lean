import VerifiedTalmud.Catalog
/-! 11:3:6. The flags mark that the groom is a Cohen and that he inherited the heave. The Mishnah says she is married even if the groom is an Israel, which disagrees with Rebbi Joḥanan unless the Israel owns the heave. He explains the Mishnah of heave the Israel inherited from his maternal grandfather, a Cohen; without inheritance an Israel owns no heave to betroth with. -/
namespace Talmud.BetrothalWithInheritedHeave
open Catalog

def words : List String := ["מַתְנִיתָא", "פְלִיגָא", "עַל", "רִבִּי", "יוֹחָנָן.", "הַמַּקְדִּישׁ", "בִּתְרוּמוֹת", "וּבְמַעְשְׂרוֹת", "וּבְמַתָּנוֹת", "וּבְמֵי", "חַטָּאת", "וּבְאֶפֶר", "חַטָּאת", "הֲרֵי", "זוּ", "מְקוּדֶּשֶׁת", "אַף", "עַל", "פִּי", "יִשְׂרָאֵל.", "פָּתַר", "לָהּ", "בְּתְרוּמָה", "שֶׁנָּפְלָה", "לוֹ", "מֵאֲבִי", "אִמּוֹ", "כֹהֵן."]

abbrev ownsHeave (cohen inherited : Bool) : Bool := cohen || inherited

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 6 = ["הֲרֵי", "זוּ", "מְקוּדֶּשֶׁת", "אַף", "עַל", "פִּי"]) ∧
    (ownsHeave false true = true ∧ ownsHeave true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 7 = ["פָּתַר", "לָהּ", "בְּתְרוּמָה", "שֶׁנָּפְלָה", "לוֹ", "מֵאֲבִי", "אִמּוֹ"]) ∧
    (ownsHeave c true = true ∧ ownsHeave false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BetrothalWithInheritedHeave
