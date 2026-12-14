import VerifiedTalmud.Catalog
/-! 5:5:5–6. The seller says the goods are the same as yesterday’s; the question matters only where the buyer does not himself recognize them. When he recognizes the same amphora, or with vessels refilled from one another; the first flag marks recognition. -/
namespace Talmud.SameAmphoraFromTheShopkeeper
open Catalog

def paragraph5 : List String := ["רִבִּי", "יִרְמיָה", "בְּעֵי", "אֲפִילוּ", "הִשְׁבִּיחַ", "לוֹ", "מִקְחוֹ.", "אִינּוּן", "חִיטָּיָא", "דִּזְבַנִּית", "מִינָּךְ", "אֶתְמֹל", "טָבִין", "הֲוִיין", "מֵאִינּוּן", "אִינּוּן."]
def paragraph6 : List String := ["תַּנִּי", "הַלּוֹקֵחַ", "מִן", "הַחֶנְוָונִי", "וְחָזַר", "וְלָקַח", "מִמֶּנּוּ", "שְׁנִיָיה.", "אִם", "מַכִּיר", "הוּא", "אֶת", "הֶחָבִית", "שֶׁהִיא", "הִיא", "מְעַשֵּׂר", "מִמֶּנּוּ", "עָלָיו.", "הָא", "אִם", "אֵינוֹ", "מַכִּיר", "אוֹתָהּ", "חָבִית", "לֹא", "בְדָא.", "הָדָא", "דְתֵימַר", "בְּאִילֵּין", "אידתיקרימא", "בְּרַם", "בְּאִילֵּין", "שְׁפָיָיא", "אוּרְחָא", "מְפַנֵּתוֹן", "אִילֵּין", "לְגַוְא", "אִילֵּין."]

def words : List String := paragraph5 ++ paragraph6
abbrev askedCase (sellerDeclaresSame buyerRecognizes : Bool) := sellerDeclaresSame && !buyerRecognizes
abbrev titheOneForOther (recognizesAmphora refilledFromEachOther : Bool) := recognizesAmphora || refilledFromEachOther

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 3 = ["רִבִּי", "יִרְמיָה", "בְּעֵי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 7).take 7 = ["אִינּוּן", "חִיטָּיָא", "דִּזְבַנִּית", "מִינָּךְ", "אֶתְמֹל", "טָבִין", "הֲוִיין"]) ∧
    (askedCase true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 24).take 10 = ["אִם", "מַכִּיר", "הוּא", "אֶת", "הֶחָבִית", "שֶׁהִיא", "הִיא", "מְעַשֵּׂר", "מִמֶּנּוּ", "עָלָיו."]) ∧
    (titheOneForOther true r = true ∧ titheOneForOther false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SameAmphoraFromTheShopkeeper
