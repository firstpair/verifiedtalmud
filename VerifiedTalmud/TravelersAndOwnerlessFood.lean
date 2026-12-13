import VerifiedTalmud.Catalog
/-! 4:10:1. In the two arrangements described, the anonymous view and Rabbi Yose differ exactly when no third party is present and food has been declared ownerless. Common permission under these two procedures requires a third party and the gift, regardless of the availability of a rock or fence for the alternative. -/
namespace Talmud.TravelersAndOwnerlessFood
open Catalog

def words : List String := ["משנה:", "הָיוּ", "מְהַלְּכִין", "בַּדֶּרֶךְ", "וְאֵין", "לוֹ", "מַה", "יֹאכַל", "נוֹתֵן", "לְאַחֵר", "לְשֶׁם", "מַתָּנָה", "וְהַלָּהּ", "מוּתָּר", "בָּהּ.", "אִם", "אֵין", "עִמָּהֶן", "אַחֵר", "מַנִּיחַ", "עַל", "הַסֶּלַע", "אוֹ", "עַל", "הַגֶּדֶר", "וְאוֹמֵר", "הֲרֵי", "הֶן", "מוּבְקָרִים", "לְכָל", "מִי", "שֶׁיַּחְפּוֹץ", "וְהַלָּהּ", "נוֹטֵל", "וְאוֹכֵל", "וְרִבִּי", "יוֹסֵי", "אוֹסֵר."]

def canEat (yose third gift abandoned : Bool) := if third then gift else !yose && abandoned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 35).take 2 = ["וְרִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (t g a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 15).take 10 = ["אִם", "אֵין", "עִמָּהֶן", "אַחֵר", "מַנִּיחַ", "עַל", "הַסֶּלַע", "אוֹ", "עַל", "הַגֶּדֶר"] ∧
     (words.drop 26).take 12 = ["הֲרֵי", "הֶן", "מוּבְקָרִים", "לְכָל", "מִי", "שֶׁיַּחְפּוֹץ", "וְהַלָּהּ", "נוֹטֵל", "וְאוֹכֵל", "וְרִבִּי", "יוֹסֵי", "אוֹסֵר."]) ∧
    (canEat false t g a ≠ canEat true t g a ↔ t = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases g <;> cases a <;> decide

theorem consequence (t g a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 7 = ["נוֹתֵן", "לְאַחֵר", "לְשֶׁם", "מַתָּנָה", "וְהַלָּהּ", "מוּתָּר", "בָּהּ."]) ∧
    ((canEat false t g a && canEat true t g a) = true ↔ t = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases g <;> cases a <;> decide

end Talmud.TravelersAndOwnerlessFood
