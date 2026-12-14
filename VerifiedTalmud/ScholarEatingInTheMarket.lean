import VerifiedTalmud.Catalog
/-! 3:2:4. The first flag marks a scholar, the second eating in the market. The second flag marks the rebuke. The text says he stopped. -/
namespace Talmud.ScholarEatingInTheMarket
open Catalog

def words : List String := ["אִית", "תַּנָּיֵי", "תַנֵּי", "שֶׁאֵין", "שִׁבְחוֹ", "שֶׁל", "תַּלְמִיד", "חָכָם", "לִהְיוֹת", "אוֹכֵל", "בַּשּׁוּק.", "כְּהָדָא", "רִבִּי", "לָעְזָר", "בְּרִבִּי", "שִׁמְעוֹן", "הֲוָה", "אֲכִיל", "בְּשׁוּקָא", "חָמְתֵיהּ", "רִבִּי", "מֵאִיר", "אֲמַר", "לֵיהּ", "בַּשׁוּקָא", "אַתְּ", "אֲכִיל.", "וּבָטַל", "גַּרְמֵיהּ."]

abbrev fitting (scholar eatsInMarket : Bool) := !(scholar && eatsInMarket)
abbrev continues (eating rebuked : Bool) := eating && !rebuked

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 13).take 3 = ["לָעְזָר", "בְּרִבִּי", "שִׁמְעוֹן"]) else
  if p = «rabbi-meir» then decide ((words.drop 19).take 3 = ["חָמְתֵיהּ", "רִבִּי", "מֵאִיר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 7 = ["שֶׁאֵין", "שִׁבְחוֹ", "שֶׁל", "תַּלְמִיד", "חָכָם", "לִהְיוֹת", "אוֹכֵל"]) ∧
    (fitting true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 22).take 4 = ["אֲמַר", "לֵיהּ", "בַּשׁוּקָא", "אַתְּ"]) ∧
    (continues e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ScholarEatingInTheMarket
