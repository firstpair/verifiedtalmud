import VerifiedTalmud.Catalog
/-! 53b:6. He is forbidden them raw and cooked. The first flag is that they are cooked; the second follows Rabbi Yehuda. Rabbi Yehuda permits one who vowed off pounded bean or wheat to chew them raw. Rabbi Yehuda of the mishna is taken to be Rabbi Yehuda bar Ilai. -/
namespace Talmud.WheatAndPoundedBeansVow
open Catalog

def words : List String := ["חטה", "חטין", "שאני", "טועם", "אסור", "בהן", "בין", "קמח", "בין", "הפת", "גריס", "גריסין", "שאני", "טועם", "אסור", "בהן", "בין", "חיין", "בין", "מבושלין", "רבי", "יהודה", "אומר", "קונם", "גריס", "או", "חטה", "שאני", "טועם", "מותר", "לכוס", "חיים:"]

abbrev forbiddenRaw (cooked yehudaView : Bool) := cooked || !yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 10 = ["גריס", "גריסין", "שאני", "טועם", "אסור", "בהן", "בין", "חיין", "בין", "מבושלין"]) ∧
    (forbiddenRaw c false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 2 = ["מותר", "לכוס"]) ∧
    (forbiddenRaw false true = false ∧ forbiddenRaw true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.WheatAndPoundedBeansVow
