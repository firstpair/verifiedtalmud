import VerifiedTalmud.Catalog
/-! 2:8:1. The nine constructors abbreviate the exact restricted items in sequence. Hold all other conditions for betrothal fixed. Compare the object with money received on sale. The conclusion concerns the effect of using the money and does not authorize a sale. -/
namespace Talmud.BetrothalWithObjectsOrTheirSaleProceeds
open Catalog

def words : List String := ["משנה:", "הַמְקַדֵּשׁ", "בְּעָרְלָה", "וּבְכִלְאֵי", "הַכֶּרֶם", "וּבְשׁוֹר", "הַנִּסְקַל", "וּבְעֶגְלָה", "עֲרוּפָה", "וּבְצִיפּוֹרֵי", "מְצוֹרָע", "בִּשְׂעַר", "נָזִיר", "וּבְפֶטֶר", "חֲמוֹר", "וּבְבָשָׂר", "בֶּחָלָב", "וּבְחוּלִין", "שֶׁנִּשְׁחֲטוּ", "בָעֲזָרָה", "אֵינָהּ", "מְקוּדֶּשֶׁת.", "מְכָרָן", "וְקִידֵּשׁ", "בִּדְמֵיהֶן", "הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת."]

inductive Item1085 where
  | orlah | vineyard | ox | calf | birds | hair | donkey | meatMilk | courtyard
  deriving DecidableEq
def valid1085 (_item : Item1085) (proceeds : Bool) := proceeds

theorem textualCase (a b : Item1085) :
    ((words.drop 1).take 21 = ["הַמְקַדֵּשׁ", "בְּעָרְלָה", "וּבְכִלְאֵי", "הַכֶּרֶם", "וּבְשׁוֹר", "הַנִּסְקַל", "וּבְעֶגְלָה", "עֲרוּפָה", "וּבְצִיפּוֹרֵי", "מְצוֹרָע", "בִּשְׂעַר", "נָזִיר", "וּבְפֶטֶר", "חֲמוֹר", "וּבְבָשָׂר", "בֶּחָלָב", "וּבְחוּלִין", "שֶׁנִּשְׁחֲטוּ", "בָעֲזָרָה", "אֵינָהּ", "מְקוּדֶּשֶׁת."]) ∧
    (valid1085 a false = valid1085 b false ∧ valid1085 a false = false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,rfl⟩

theorem consequence (i : Item1085) (p : Bool) :
    ((words.drop 22).take 6 = ["מְכָרָן", "וְקִידֵּשׁ", "בִּדְמֵיהֶן", "הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת."]) ∧
    (valid1085 i p ≠ valid1085 i false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> simp [valid1085]

end Talmud.BetrothalWithObjectsOrTheirSaleProceeds
