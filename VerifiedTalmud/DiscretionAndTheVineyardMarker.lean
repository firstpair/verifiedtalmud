import VerifiedTalmud.Catalog
/-! 5:1:10. The opening Mishnah places the coin declaration alongside Simeon ben Gamliel’s discussion of marking. Model the anonymous objection by requiring the coin arrangement to remain unmarked. Count either marking or setting aside coins as taking a precaution. This compares visibility and does not decide legal effectiveness. -/
namespace Talmud.DiscretionAndTheVineyardMarker
open Catalog

def words : List String := ["וִיצַיֵין.", "אִם", "מְצוּיָין", "הוּא", "הֵיאַךְ", "נִקְרָא", "הוּא", "צָנוּעַ."]

def context5s1p1 : List String := ["משנה:", "כֶּרֶם", "רְבָעִי", "מְצַיְינִים", "אוֹתוֹ", "בְקוֹזְזוֹת", "אֲדָמָה", "וְשֶׁל", "עָרְלָה", "בְחַרְסִית", "וְשֶׁל", "קְבָרוֹת", "בְּסִיד", "וּמַמְחֶה", "וְשׁוֹפֵךְ.", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "בַּמֶּה", "דְבָרִים", "אֲמוּרִים", "בַּשְּׁבִיעִית", "וְהַצְּנוּעִין", "מַנִּיחִין", "אֶת", "הַמָּעוֹת", "וְאוֹמֵר", "כָּל", "הַנִּלְקָט", "מִזֶּה", "מְחוּלָּל", "עַל", "הַמָּעוֹת", "הָאֵלּוּ."]
abbrev discreet1794 (marked coins : Bool) := coins && !marked
abbrev precaution1794 (marked coins : Bool) := marked || coins
def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context5s1p1.drop 16).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (m c : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 8 = ["וִיצַיֵין.", "אִם", "מְצוּיָין", "הוּא", "הֵיאַךְ", "נִקְרָא", "הוּא", "צָנוּעַ."]) ∧
    (discreet1794 m c = true ↔ m = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 1).take 7 = ["אִם", "מְצוּיָין", "הוּא", "הֵיאַךְ", "נִקְרָא", "הוּא", "צָנוּעַ."]) ∧
    ((precaution1794 false c = precaution1794 true c ∧ discreet1794 false c ≠ discreet1794 true c) ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DiscretionAndTheVineyardMarker
