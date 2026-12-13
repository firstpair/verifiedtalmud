import VerifiedTalmud.Catalog
/-! 3:3:5. For a quantity in whole groups of ten, the proposed scopes differ by nine parts per group. The calculation leaves his legal question open. Only an empty quantity makes the two proposals numerically indistinguishable. -/
namespace Talmud.YonaOnOneTenthOrAll
open Catalog

def words : List String := ["רִבִּי", "זְעִירָא", "בָּעֵי", "הִפְרִישׁ", "עָלָיו", "שֵׁינִי", "מִמָּקוֹם", "אַחֵר", "נִפְטָר", "אוֹ", "כְבָר", "תְּפָשָׂתוֹ", "מְחִיצָה.", "רִבִּי", "יוֹנָה", "בָּעֵי", "עָשָׂה", "כוּלּוֹ", "שֵׁינִי", "לְמָקוֹם", "אֶחָד", "כּוּלּוֹ", "נִתְפָּשׂ", "אוֹ", "לֹא", "נִתְפָּשׂ", "אֶלָּא", "אֶחָד", "מֵעֲשָׂרָה", "שֶׁיֵּשׁ", "בּוֹ."]

def allParts (tens : Nat) := 10 * tens
def titheParts (tens : Nat) := tens

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 13).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 13).take 18 = ["רִבִּי", "יוֹנָה", "בָּעֵי", "עָשָׂה", "כוּלּוֹ", "שֵׁינִי", "לְמָקוֹם", "אֶחָד", "כּוּלּוֹ", "נִתְפָּשׂ", "אוֹ", "לֹא", "נִתְפָּשׂ", "אֶלָּא", "אֶחָד", "מֵעֲשָׂרָה", "שֶׁיֵּשׁ", "בּוֹ."]) ∧
    (allParts n - titheParts n = 9 * n) := by
  refine ⟨by decide, ?_⟩
  unfold allParts titheParts
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 21).take 10 = ["כּוּלּוֹ", "נִתְפָּשׂ", "אוֹ", "לֹא", "נִתְפָּשׂ", "אֶלָּא", "אֶחָד", "מֵעֲשָׂרָה", "שֶׁיֵּשׁ", "בּוֹ."]) ∧
    (allParts n = titheParts n ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  unfold allParts titheParts
  omega

end Talmud.YonaOnOneTenthOrAll
