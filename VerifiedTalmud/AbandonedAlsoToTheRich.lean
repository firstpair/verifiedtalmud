import VerifiedTalmud.Catalog
/-! 6:1:4. Flags: abandoned to the poor, also to the rich, and the view of the House of Hillel. They restrict the verse “abandon it” to this case and hold that elsewhere abandonment to the poor suffices. -/
namespace Talmud.AbandonedAlsoToTheRich
open Catalog

def words : List String := ["מַה", "מְקַיְימִין", "בֵּית", "הִלֵּל", "טַעֲמֵהוֹן", "דְּבֵית", "שַׁמַּאי.", "תַּעֲזוֹב", "אוֹתָם", "מִיעוּט", "זוּ", "לָעֲנִיִים", "וְלֹא", "לָעֲשִׁירִים.", "אֲבָל", "מַה", "שֶׁנֶּאֱמַר", "בְּמָקוֹם", "אַחֵר", "בֵּין", "לָעֲנִיִים", "בֵּין", "לָעֲשִׁירִים.", "מַה", "מְקַיְימִין", "בֵּית", "שַׁמַּאי", "טַעֲמֵהוֹן", "דְּבֵית", "הִלֵּל.", "תִּשְׁמְטֶנָּה", "וּנְטַשְׁתָּהּ", "נְטִישָׁה", "מִיעוּט", "זֶה", "בֵּין", "לָעֲנִיִים", "בֵּין", "לָעֲשִׁירִים.", "אֲבָל", "מַה", "שֶׁנֶּאֱמַר", "בְּמָקוֹם", "אַחֵר", "לָעֲנִיִים", "אֲבָל", "לֹא", "לָעֲשִׁירִים.", "אָמַר", "רִבִּי", "אָבִין", "לִישָׁן", "מַתְנִיתָא", "מְסַיְיעָא", "לְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "עַד", "שֶׁיַּבְקִיר", "אַף", "לָעֲשִׁירִים", "כִּשְׁמִיטָּה."]

abbrev abandoned (toPoor toRich hillel : Bool) := toPoor && (toRich || !hillel)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 48).take 4 = ["אָמַר", "רִבִּי", "אָבִין", "לִישָׁן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 54).take 5 = ["לְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "עַד"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 58).take 5 = ["עַד", "שֶׁיַּבְקִיר", "אַף", "לָעֲשִׁירִים", "כִּשְׁמִיטָּה."]) ∧
    (abandoned true r true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 31).take 8 = ["וּנְטַשְׁתָּהּ", "נְטִישָׁה", "מִיעוּט", "זֶה", "בֵּין", "לָעֲנִיִים", "בֵּין", "לָעֲשִׁירִים."]) ∧
    (abandoned true r false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AbandonedAlsoToTheRich
