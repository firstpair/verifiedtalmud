import VerifiedTalmud.Catalog
/-! 10:2:1–2. The first flag selects Rabbi Yose’s view, the second the ceiling rather than the plaster above it. Rabbi Yose: the lower owner gives the ceiling and the upper owner the plaster. The first flag marks a collapse, the second that the owner of the house repaired it. As in the mishna, until the house owner repairs it the upper owner goes down and lives below; the baraita applies this even to the place of the oven or the stove. -/
namespace Talmud.CollapsedUpperStorey
open Catalog

def paragraph1 : List String := ["משנה:", "הַבַּיִת", "וְהָעֲלִיָיה", "שֶׁל", "שְׁנַיִם", "נִפְחֲתָה", "הָעֲלִיָיה", "וְאֵין", "בַּעַל", "הַבַּיִת", "רוֹצֶה", "לְתַקֵּן", "הֲרֵי", "בַּעַל", "הָעֲלִיָיה", "יוֹרֵד", "וְדָר", "לְמַטָּה", "עַד", "שֶׁיְּתַקֵּן", "לוֹ", "אֶת", "הָעֲלִיָיה.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "הַתַּחְתּוֹן", "נוֹתֵן", "אֶת", "הַתִּקְרָה", "וְהָעֶלְיוֹן", "אֶת", "הַמַּעֲזֵיבָה."]
def paragraph2 : List String := ["הלכה:", "הַבַּיִת", "וְהָעֲלִיָיה", "שֶׁלִּשְׁנַיִם", "כול׳.", "תַּנֵּי.", "נִפְחַת", "מְקוֹם", "הַתַּנּוּר", "יוֹרֵד", "לְמַטָּה.", "מְקוֹם", "הַכִּירָה", "יוֹרֵד", "לְמַטָּה.", "אֶלָּא", "דּוּ", "אֲמַר", "לֵיהּ.", "עֲבִיד", "לָךְ", "סוּלָּם", "דְּלָא", "תִיהֲוֵי", "עֲלִיל", "וּנְפִיק", "גַּו", "בֵּיתִי."]

def words : List String := paragraph1 ++ paragraph2
abbrev livesBelow (upperBroken repaired : Bool) := upperBroken && !repaired
abbrev lowerPays (yoseView ceiling : Bool) := !yoseView || ceiling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 23).take 4 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר", "הַתַּחְתּוֹן"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 23).take 10 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר", "הַתַּחְתּוֹן", "נוֹתֵן", "אֶת", "הַתִּקְרָה", "וְהָעֶלְיוֹן", "אֶת", "הַמַּעֲזֵיבָה."]) ∧
    (lowerPays true true = true ∧ lowerPays true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 39).take 5 = ["נִפְחַת", "מְקוֹם", "הַתַּנּוּר", "יוֹרֵד", "לְמַטָּה."]) ∧
    (livesBelow true false = true ∧ livesBelow b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CollapsedUpperStorey
