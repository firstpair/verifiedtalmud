import VerifiedTalmud.Catalog
/-! 5:2:6. Two Amoraim disagree: one reads it as reproach, the other as praise. Seeing the righteous is meritorious. The first flag marks seeing a righteous man, the second the praise reading. -/
namespace Talmud.LookingAfterMosesForShameOrPraise
open Catalog

def words : List String := ["כְּתִיב", "וְהִבִּיטוּ", "אַחֲרֵי", "מֹשֶׁה", "עַד", "בּוֹאוֹ", "הָאֹהֱלָה.", "תְּרֵין", "אֲמוֹרִין.", "חַד", "אָמַר", "לִגְנַאי.", "וְחַד", "אָמַר", "לִשְׁבָח.", "מָאן", "דָּאָמַר", "לִגְנַאי.", "חֲמוּן", "שֻׁקִּין", "חֲמוּן", "כָּרְעִין", "חֲמוּן", "קּוּפְדָּן.", "אֲכִיל", "מִן", "דִּיהוּדָאֵי", "וְשָׁתִי", "מִן", "דִּיהוּדָאֵי.", "כָּל", "מִדְּלֵיהּ", "מִן", "דִּיהוּדָאֵי.", "וּמָאן", "דָּאָמַר", "לִשְׁבָח.", "מֵחְמֵי", "צַדִּיקַיָּא", "וּמַזְכִּי", "[טוֹבִיָּא", "דִּזְכָת", "לְמֵחְמֵי", "יָתֵיהּ.]"]

abbrev readings : List String := ["shame", "praise"]
abbrev meritorious (seesRighteous forPraise : Bool) : Bool := seesRighteous && forPraise

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 2).take 2 = ["אַחֲרֵי", "מֹשֶׁה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 7).take 2 = ["תְּרֵין", "אֲמוֹרִין."]) ∧
    (readings.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 34).take 6 = ["וּמָאן", "דָּאָמַר", "לִשְׁבָח.", "מֵחְמֵי", "צַדִּיקַיָּא", "וּמַזְכִּי"]) ∧
    (meritorious true true = true ∧ meritorious true false = false ∧ meritorious false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.LookingAfterMosesForShameOrPraise
