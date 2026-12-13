import VerifiedTalmud.Catalog
/-! 8:8:4. For the gift formula, distinguish present acquisition from eventual receipt. Model receipt through acquisition or enforcement against the heirs. In the model, enforcement guarantees receipt on either view while leaving the legal ground open. -/
namespace Talmud.GiftAndObligationOfHeirs
open Catalog

def words : List String := ["הָאוֹמֵר.", "שָׂדֶה", "פְלוֹנִית", "נָתַתִּי", "לִפְלוֹנִי.", "נְתוּנָה", "לוֹ.", "תְּהֵא", "שֶׁלּוֹ.", "יִנְחַל", "פְּלוֹנִי", "בִנְכָסַיי.", "יַחֲזִק", "פְּלוֹנִי", "בִנְכָסַיי.", "לֹא", "אָמַר", "כְּלוּם.", "תִּינָּתֵן", "לוֹ", "מַתָּנָה.", "רִבִּי", "אוֹמֵר.", "זָכָה.", "וַחֲכָמִים", "אוֹמְרִים.", "לֹא", "זָכָה.", "וְכוֹפִין", "אֶת", "הַיּוֹרְשִים", "לְקַיֵים", "דִּבְרֵי", "הַמֵּת.", "תַּנֵּי.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "אַף", "הַכּוֹתֵב", "דִּיאֵתֶימוֹן", "בְּלַעַז", "הֲרֵי", "זוֹ", "כְמַתָּנָה.", "רִבִּי", "חָנִין", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "חִיזַּרְתִּי", "עַל", "כָּל", "בַּעֲלֵי", "לְשׁוֹנוֹת", "לֵידַע", "מָהוּ", "דִּיאֵתֶימוֹן", "וְלֹא", "אָמַר", "לִי", "אָדָם", "דָּבָר."]

def outcome (rabbi enforce : Bool) := rabbi || enforce

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 21).take 2 = ["רִבִּי", "אוֹמֵר."]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 50).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 18).take 3 = ["תִּינָּתֵן", "לוֹ", "מַתָּנָה."] ∧
     (words.drop 21).take 3 = ["רִבִּי", "אוֹמֵר.", "זָכָה."] ∧
     (words.drop 24).take 4 = ["וַחֲכָמִים", "אוֹמְרִים.", "לֹא", "זָכָה."]) ∧
    (outcome true e ≠ outcome false e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 28).take 6 = ["וְכוֹפִין", "אֶת", "הַיּוֹרְשִים", "לְקַיֵים", "דִּבְרֵי", "הַמֵּת."]) ∧
    (outcome r true = true ∧ (outcome r false = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.GiftAndObligationOfHeirs
