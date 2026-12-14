import VerifiedTalmud.Catalog
/-! 11:3:4. The first flag adopts his reading, the second says the matter is absorbed in the food. The passage does not specify which clause of the Mishnah he means. Every such statement is a tradition in the name of Rebbi Eleazar; on other topics the theorem leaves Rebbi Zeira as the speaker. -/
namespace Talmud.ZeiraTransmitsEleazar
open Catalog

def words : List String := ["רִבִּי", "זְעִירָא", "בְשֵׁם", "רִבִּי", "לָעְזָר", "אָמַר", "מַתְנִיתִין", "בְּמוּבְלָעַת", "בְּאוֹכֶל.", "רִבִּי", "זְעִירָא", "כָּל", "דִּתְרוּמוֹת", "וְדִּטָהֳרוֹת", "שְׁמוּעָה", "בְשֵׁם", "רִבִּי", "לָעְזָר."]

abbrev covered (zeiraReading absorbedInFood : Bool) : Bool := !zeiraReading || absorbedInFood
def sourceOf (onHeaveOrPurity : Bool) (speaker : Person) : Person := if onHeaveOrPurity then «rabbi-elazar-b-pedat» else speaker

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 5 = ["רִבִּי", "זְעִירָא", "בְשֵׁם", "רִבִּי", "לָעְזָר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 4 = ["בְשֵׁם", "רִבִּי", "לָעְזָר", "אָמַר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 5).take 3 = ["אָמַר", "מַתְנִיתִין", "בְּמוּבְלָעַת"]) ∧
    (covered true true = true ∧ covered true false = false ∧ covered false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 11).take 6 = ["כָּל", "דִּתְרוּמוֹת", "וְדִּטָהֳרוֹת", "שְׁמוּעָה", "בְשֵׁם", "רִבִּי"]) ∧
    (sourceOf true «rav-zera» = «rabbi-elazar-b-pedat» ∧ sourceOf false «rav-zera» = «rav-zera») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZeiraTransmitsEleazar
