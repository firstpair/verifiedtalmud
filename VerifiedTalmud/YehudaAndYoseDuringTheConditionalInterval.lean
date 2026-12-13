import VerifiedTalmud.Catalog
/-! 7:4:1. Encode the uncertain formulation by the two possible divorce statuses and the definite formulation by continued marriage. The shared status is marriage. This is a model of the interim descriptions. Among the two views, allowing both possible values characterizes Yose’s formulation. That comparison is separate from the later assessment of the cause of death. -/
namespace Talmud.YehudaAndYoseDuringTheConditionalInterval
open Catalog

def words : List String := ["משנה:", "זֶה", "גִּיטֵּיךְ", "מֵהַיּוֹם", "אִם", "מַתִּי", "מֵחוֹלִי", "זֶה", "וְעָמַד", "וְהוֹלֵךְ", "בַּשּׁוּק", "וְחָלָה", "וָמֵת", "אוֹמְדִין", "אוֹתוֹ", "אִם", "מַחֲמַת", "חוֹלִי", "הָרִאשׁוֹן", "מֵת", "הֲרֵי", "זֶה", "גֵט", "וְאִם", "לָאו", "אֵינוֹ", "גֵט.", "לֹא", "תִתְיַיחֵד", "עִמּוֹ", "אֶלָּא", "בִפְנֵי", "עֵדִים", "אֲפִילוּ", "עֶבֶד", "אֲפִילוּ", "שִׁפְחָה", "חוּץ", "מִשִּׁפְחָתָהּ", "מִפְּנֵי", "שֶׁלִּיבָּהּ", "גַּס", "בְּשִׁפְחָתָהּ.", "וּמַה", "הִיא", "בְאוֹתָן", "הַיָּמִים.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "כְּאֵשֶׁת", "אִישׁ", "לְכָל", "דָּבָר.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "מְגוֹרֶשֶׁת", "וְאֵינָהּ", "מְגוֹרֶשֶׁת."]

def possibilities (p : Person) := if p = «rabbi-yehudah-b-ilai» then [false] else if p = «rabbi-yose-b-chalafta» then [false,true] else []

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 48).take 1 = ["יְהוּדָה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 55).take 1 = ["יוֹסֵי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 43).take 4 = ["וּמַה", "הִיא", "בְאוֹתָן", "הַיָּמִים."] ∧
     (words.drop 50).take 4 = ["כְּאֵשֶׁת", "אִישׁ", "לְכָל", "דָּבָר."] ∧
     (words.drop 57).take 3 = ["מְגוֹרֶשֶׁת", "וְאֵינָהּ", "מְגוֹרֶשֶׁת."]) ∧
    (b ∈ possibilities «rabbi-yehudah-b-ilai» ∧ b ∈ possibilities «rabbi-yose-b-chalafta» ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p : Person) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 45).take 2 = ["בְאוֹתָן", "הַיָּמִים."] ∧
     (words.drop 47).take 3 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר"] ∧
     (words.drop 54).take 3 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר"]) ∧
    (p = «rabbi-yehudah-b-ilai» ∨ p = «rabbi-yose-b-chalafta» → ((true ∈ possibilities p ∧ false ∈ possibilities p) ↔ p = «rabbi-yose-b-chalafta»)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl|rfl) <;> decide

end Talmud.YehudaAndYoseDuringTheConditionalInterval
