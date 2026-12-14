import VerifiedTalmud.Catalog
/-! 1:1:7–8. The flag records that greens were picked from the plant kept for seed. The flag records whether the item has real substance, the feature the reply singles out. -/
namespace Talmud.CorianderForSeed
open Catalog

def paragraph7 : List String := ["רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "אָמַר", "פָּטוּר", "מִן", "הָדָא", "כּוּסְבָּר", "שֶׁזְּרָעָהּ", "לְזֶרַע", "יַרְקָהּ", "פָּטוּר.", "שַׁנְיָיא", "הִיא", "כּוּסְבָּר", "שֶׁיֵּשׁ", "לוֹ", "גוֹרֶן", "אֲחֶרֶת.", "וְהַיי", "דָא", "אָמַר", "דָּא", "הַמְּקַיֵים", "מְלֵיאָה", "שֶׁלְכְּרוּב", "לְזֶרַע", "בָּטְלָה", "דַעְתּוֹ", "קְלָחִין", "יְחִידִין", "לֹא", "בָטְלָה", "דַעְתּוֹ.", "אָמַר", "רִבִּי", "יוֹנָה", "וְהוּא", "שֶׁלִּיקֵּט", "יָרָק.", "אֲבָל", "אִם", "לֹא", "לִיקֶּט", "יָרָק", "כָּךְ", "אָנוּ", "אוֹמְרִים", "עֵצִים", "חַיָיבִין", "בְּמַעְשְׂרוֹת."]
def paragraph8 : List String := ["מַהוּ", "שֶׁיְּהוּ", "אֲסוּרִין", "מִשּׁוּם", "גֶּזֶל.", "וְכִי", "עֵצִים", "אֵינָן", "אֲסוּרִין", "מִשּׁוּם", "גֶּזֶל.", "מַה", "צְרִיכָא", "לֵיהּ", "כְּגוֹן", "אִילֵּין", "תּוּתַיָיא", "דְּלָא", "אִית", "בְּהוֹן", "מַמָּשׁ."]

def words : List String := paragraph7 ++ paragraph8
abbrev exempt (pickedGreens : Bool) := pickedGreens
abbrev theft (substance : Bool) := substance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 1).take 1 = ["הִילָא"]) else
  if p = «rabbi-yonah» then decide ((words.drop 38).take 1 = ["יוֹנָה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 36).take 6 = ["אָמַר", "רִבִּי", "יוֹנָה", "וְהוּא", "שֶׁלִּיקֵּט", "יָרָק."]) ∧
    (exempt p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 53).take 5 = ["מַהוּ", "שֶׁיְּהוּ", "אֲסוּרִין", "מִשּׁוּם", "גֶּזֶל."] ∧
     (words.drop 70).take 4 = ["דְּלָא", "אִית", "בְּהוֹן", "מַמָּשׁ."]) ∧
    (theft a ≠ theft b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CorianderForSeed
