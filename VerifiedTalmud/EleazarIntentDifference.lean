import VerifiedTalmud.Catalog
/-! 1:1:10. Hold the preceding conditions fixed. Compare only the element of intention in the two readings. The final rhetorical question motivates testing the negative case. The conclusion identifies the view only among the two named alternatives. -/
namespace Talmud.EleazarIntentDifference
open Catalog

def words : List String := ["עַד", "כְּדוֹן", "בְּיִשְׂרָאֵל.", "בַּגּוֹיִם.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "אֶלְעָזָר.", "כְּתִיב", "הִנִּךָ", "מֵת", "עַל", "הָאִשָּׁה", "אֲשֶׁר", "לָקַחְתָּ", "וְהִיא", "בְעוּלַת", "בָּעַל.", "עַל", "הַבְּעוּלוֹת", "הֶן", "חַיָיבִין.", "וְאֵינָן", "חַיָיבִין", "עַל", "הָאֲרוּסוֹת.", "מִילְּתֵיהּ", "דְּרִבִּי", "אֶלְעָזָר", "אָמְרָה.", "וְהוּא", "שֶׁנִּתְכַּוֵון", "לִקְנוֹתָהּ.", "מִילְּתֵיהּ", "דִּשְׁמוּאֵל", "אָמְרָה.", "אֲפִילוּ", "לֹא", "נִתְכַּוֵון", "לִקְנוֹתָהּ.", "דָּמַר", "רִבִּי", "יוֹנָה", "בְשֵׁם", "שְׁמוּאֵל.", "זוֹנָה", "עוֹמֶדֶת", "בַּחֲלוֹן.", "בָּאוֹ", "עָלֶיהָ", "שְׁנַיִם.", "הָרִאשׁוֹן", "אֵינוֹ", "נֶהֱרַג", "וְהַשֵּׁינִי", "נֶהֱרַג", "עַל", "יָדָיו.", "וְכִי", "נִתְכַּוֵּון", "הָרִאשׁוֹן", "לִקְנוֹתָהּ."]

def applies (p : Person) (intent : Bool) := p = «shmuel-(amora)» ∨ intent = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 5).take 1 = ["אַבָּהוּ"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 45).take 1 = ["שְׁמוּאֵל."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 8).take 1 = ["אֶלְעָזָר."]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 31).take 3 = ["וְהוּא", "שֶׁנִּתְכַּוֵון", "לִקְנוֹתָהּ."] ∧
     (words.drop 37).take 4 = ["אֲפִילוּ", "לֹא", "נִתְכַּוֵון", "לִקְנוֹתָהּ."]) ∧
    ((applies «shmuel-(amora)» i ↔ applies «rabbi-elazar-b-pedat» i) ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> simp [applies] <;> decide

theorem consequence (p : Person) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 34).take 3 = ["מִילְּתֵיהּ", "דִּשְׁמוּאֵל", "אָמְרָה."] ∧
     (words.drop 59).take 4 = ["וְכִי", "נִתְכַּוֵּון", "הָרִאשׁוֹן", "לִקְנוֹתָהּ."]) ∧
    ((p = «shmuel-(amora)» ∨ p = «rabbi-elazar-b-pedat») → (applies p false ↔ p = «shmuel-(amora)»)) := by
  refine ⟨by decide, ?_⟩
  intro _
  simp [applies]

end Talmud.EleazarIntentDifference
