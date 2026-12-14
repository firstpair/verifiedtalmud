import VerifiedTalmud.Catalog
/-! 3:2:3. Both the one who cuts it and the one who immerses it. The tube was cut in order to be immersed. The translation gives this answer without his name. -/
namespace Talmud.CuttingTubeForSancta
open Catalog

def words : List String := ["הַחוֹתֵךְ", "מִשְּׁפוֹפֶרֶת", "הַקּוֹדֶשׁ.", "חוֹתְכָהּ", "וּמַטְבִּילָהּ", "טְעוּן", "טְבִילָה.", "נִיחָא", "חוֹתְכָהּ.", "מַטְבִּילָהּ.", "וְיַכְרִכֶינָּה", "(בְּשִׂיט)", "[בְּסִיב]", "וְיַטְבִּילָהּ.", "אָמַר", "רִבִּי", "אִילָא.", "תִּיפְתָּר", "שֶׁחֲתַכָהּ", "עַל", "מְנָת", "לָהַטְבִּילָהּ.", "אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "עַד", "כָּאן", "בְּקוֹדְשֵׁי", "מִקְדָּשׁ", "הַמְקוּדָּשִׁים.", "מִיכָּן", "וְהֵילָךְ", "בְּחוּלִין", "שֶׁנַּעֲשׂוּ", "עַל", "טַהֲרַת", "הַקּוֹדֶשׁ."]

abbrev needsImmersion (cuts immerses : Bool) := cuts || immerses
abbrev immerserBound (immerses cutToImmerse : Bool) := immerses && cutToImmerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 14).take 3 = ["אָמַר", "רִבִּי", "אִילָא."]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 22).take 5 = ["אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  false

theorem textualCase (c i : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 3).take 4 = ["חוֹתְכָהּ", "וּמַטְבִּילָהּ", "טְעוּן", "טְבִילָה."]) ∧
    (needsImmersion c i = false ↔ c = false ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

theorem consequence (i c : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 17).take 5 = ["תִּיפְתָּר", "שֶׁחֲתַכָהּ", "עַל", "מְנָת", "לָהַטְבִּילָהּ."]) ∧
    (immerserBound i c = true ↔ i = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> decide

end Talmud.CuttingTubeForSancta
