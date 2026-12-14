import VerifiedTalmud.Catalog
/-! 1:1:14. The flags mark an intention for food at planting and a later intention for food. Either makes it liable, since a thought of obligation, once mixed in, binds; a later thought of hedge cannot undo an earlier thought of food. The flags mark the inner part for food, the outer part for a hedge, and which part is meant. The inner part is liable and the outer exempt. Rebbi Yose of the Mishnah is Rebbi Yose ben Ḥalafta. -/
namespace Talmud.HedgeTreeTurnedToFood
open Catalog

def words : List String := ["נְטָעוֹ", "לִסְיָיג", "וְחִישֵּׁב", "עָלָיו", "לְמַאֲכָל", "בָּא", "בְמַחֲשָׁבָה.", "לְמַאֲכָל", "וְחִישֵּׁב", "עָלָיו", "לִסְיָיג", "לֹא", "כָּל", "הִימֵינוּ.", "נְטָעוֹ", "שָׁנָה", "רִאשׁוֹנָה", "לִסְיָיג", "מִכָּאן", "וְאֵילָךְ", "חִישֵּׁב", "עָלָיו", "לְמַאֲכָל", "מִכֵּיוָן", "שֶׁחִישֵּׁב", "בּוֹ", "מַחֲשֶׁבֶת", "חִיּוּב", "יְהֵא", "חַיָיב.", "וְהָתַנִּינָן", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "אֲפִילוּ", "הַפְּנִימִי", "לְמַאֲכָל", "וְהַחִיצוֹן", "לִסְיָיג", "הַפְּנִימִי", "חַיָיב", "וְהַחִיצוֹן", "פָּטוּר.", "תַּמָּן", "לְמַאֲכָל", "לְמַאֲכָל", "לְעוֹלָם.", "לִסְיָיג", "לִסְיָיג", "לְעוֹלָם.", "בְּרַם", "הָכָא", "מִכֵּיוָן", "שֶׁעִירֵב", "בּוֹ", "מַחֲשֶׁבֶת", "חִיּוּב", "יְהֵא", "חַיָיב."]

abbrev orlahDue (firstFood laterFood : Bool) : Bool := firstFood || laterFood
abbrev partDue (innerFood outerFence isInner : Bool) : Bool := if isInner then innerFood else !outerFence

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 31).take 3 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר"]) else
  false

theorem textualCase (f l : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 5 = ["נְטָעוֹ", "לִסְיָיג", "וְחִישֵּׁב", "עָלָיו", "לְמַאֲכָל"]) ∧
    (orlahDue f l = false ↔ f = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 34).take 5 = ["אֲפִילוּ", "הַפְּנִימִי", "לְמַאֲכָל", "וְהַחִיצוֹן", "לִסְיָיג"]) ∧
    (partDue true true i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.HedgeTreeTurnedToFood
