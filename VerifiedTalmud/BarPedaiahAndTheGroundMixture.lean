import VerifiedTalmud.Catalog
/-! 4:7:4. Take the figs in the surrounding discussion as the subject of the local exception. Other produce is outside this exception. Test both states of preparation under the ordinary rule and the one local extension. -/
namespace Talmud.BarPedaiahAndTheGroundMixture
open Catalog

def words : List String := ["בַּר", "פְּדָיָה", "אָמַר", "טוֹחֵן", "וּמַתִּיר.", "וְאַף", "עַל", "גַּב", "דְּבַר", "פְּדָיָה", "אָמַר", "אֵין", "בְּלִילָה", "אֶלָּא", "לְיַיִן", "וּלְשֶׁמֶן", "בִּלְבַד.", "מוֹדֶה", "הוּא", "הָכָא", "שֶׁהֵן", "נִבְלָלוֹת."]

inductive Kind1832 where | wine | oil | figs | other deriving DecidableEq
abbrev ordinary1832 : Kind1832 → Bool | .wine | .oil => true | _ => false
abbrev mix1832 (k : Kind1832) (ground : Bool) := ordinary1832 k || (decide (k = .figs) && ground)

def inPassage (p : Person) : Bool :=
  if p = «bar-pedaiah» then decide ((words.drop 0).take 2 = ["בַּר", "פְּדָיָה"]) else
  false

theorem textualCase (k : Kind1832) (g : Bool) :
    (inPassage «bar-pedaiah» = true ∧
     (words.drop 11).take 6 = ["אֵין", "בְּלִילָה", "אֶלָּא", "לְיַיִן", "וּלְשֶׁמֶן", "בִּלְבַד."] ∧
     (words.drop 17).take 5 = ["מוֹדֶה", "הוּא", "הָכָא", "שֶׁהֵן", "נִבְלָלוֹת."]) ∧
    ((mix1832 k g = true ∧ ordinary1832 k = false) ↔ k = .figs ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases g <;> decide

theorem consequence (k : Kind1832) :
    (inPassage «bar-pedaiah» = true ∧
     (words.drop 0).take 5 = ["בַּר", "פְּדָיָה", "אָמַר", "טוֹחֵן", "וּמַתִּיר."] ∧
     (words.drop 17).take 5 = ["מוֹדֶה", "הוּא", "הָכָא", "שֶׁהֵן", "נִבְלָלוֹת."]) ∧
    ((mix1832 k true = true ∧ mix1832 k false = true) ↔ k = .wine ∨ k = .oil) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.BarPedaiahAndTheGroundMixture
