import VerifiedTalmud.Catalog
/-! 1:4:14. The reason says the one never comes out without the other. Rabbi Aḥa and Rabbi Ḥinena, who transmit the ruling in Rabbi Yoḥanan’s name, are not modeled. The ruling itself is cited as a difficulty. The model records only the dependence stated in the reason. -/
namespace Talmud.SeedNeverWithoutUrine
open Catalog

def words : List String := ["שִׁכְבַת", "זַרְעָן.", "וְלֹא", "כֵן", "אָמַר", "רִבִּי", "אָחָא", "רִבִּי", "חִינְנָא", "בָשֵׁם", "רִבִּי", "יוֹחָנָן.", "שִׁכְבַת", "זַרְעוֹ", "שֶׁלְּגוֹי", "טְהוֹרָה.", "שֶׁאֵי", "אֶיפְשַׁר", "לְשִׁכְבַת", "זֶרַע", "לָצֵאת", "בְּלֹא", "מֵימֵי", "רַגְלַיִם."]

abbrev emitted (seed urine : Bool) := !seed || urine

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 1 = ["יוֹחָנָן."]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 8 = ["שֶׁאֵי", "אֶיפְשַׁר", "לְשִׁכְבַת", "זֶרַע", "לָצֵאת", "בְּלֹא", "מֵימֵי", "רַגְלַיִם."]) ∧
    (emitted true u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 4 = ["שִׁכְבַת", "זַרְעוֹ", "שֶׁלְּגוֹי", "טְהוֹרָה."]) ∧
    (emitted false u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.SeedNeverWithoutUrine
