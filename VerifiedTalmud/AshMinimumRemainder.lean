import VerifiedTalmud.Catalog
/-! 2:1:8. Measure the total and the olive-sized minimum in common integer units. The remainder must be positive. One unit above the minimum, no larger amount can be taken without consuming the whole. -/
namespace Talmud.AshMinimumRemainder
open Catalog

def words : List String := ["וְהֵרִים.", "וְאֵין", "וְהֵרִים", "אֶלָּא", "בְשֶׁשִּׁיֵיר.", "אֲשֶׁר", "תֹּאכַל.", "אֵין", "אֲכִילָה", "אֶלָּא", "בִכְזַיִת.", "הָיָה", "בְכוּלֹּו", "כְזַיִת.", "לִיטּוֹל", "מִקְצָתוֹ", "אֵין", "אַתְּ", "יָכוֹל", "שֶׁאֵין", "בוֹ", "כְזַיִת.", "לִיטּוֹל", "אֶת", "כּוּלּוֹ", "אֵין", "אַתְּ", "יָכוֹל", "שֶׁאֵין", "כָּאן", "שִׁיּיוּר.", "וְהֵרִים", "אֲשֶׁר", "תֹּאכַל", "הָאֵשׁ.", "יָכוֹל", "עֵצִים.", "תַּלְמוּד", "לוֹמַר", "עוֹלָה.", "אִי", "עוֹלָה", "יָכוֹל", "אֵיבָרֵי", "עוֹלָה.", "תַּלְמוּד", "לוֹמַר", "אֲשֶׁר", "תֹּאכַל", "הָאֵשׁ.", "הָא", "כֵיצַד.", "חוֹתֶה", "מִן", "הַמְאוּכָּלוֹת", "הַפְּנִימִיּוֹת", "וְיוֹרֵד.", "מִצְוָה", "לְהַקְדִּים", "אֵשׁ", "לָעֵצִים.", "שֶׁנֶּאֱמַר", "וְעָרְכוּ", "עֵצִים", "עַל", "הָאֵשׁ.", "קִידֵּם", "עֵצִים", "לָאֵשׁ.", "סִידֵּר", "עַד", "שֶׁלֹּא", "תָרַם", "מַשְׁחִיל", "וְתוֹרֵם", "מְפָרֵק", "וְתוֹרֵם."]

def feasible (total minimum take : Nat) := minimum ≤ take ∧ take < total

theorem textualCase (total minimum : Nat) :
    ((words.drop 7).take 4 = ["אֵין", "אֲכִילָה", "אֶלָּא", "בִכְזַיִת."] ∧
     (words.drop 22).take 9 = ["לִיטּוֹל", "אֶת", "כּוּלּוֹ", "אֵין", "אַתְּ", "יָכוֹל", "שֶׁאֵין", "כָּאן", "שִׁיּיוּר."]) ∧
    ((∃ take, feasible total minimum take) ↔ minimum < total) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨t, a, b⟩
    omega
  · intro h
    exact ⟨minimum, Nat.le_refl _, h⟩

theorem consequence (m t : Nat) :
    ((words.drop 11).take 3 = ["הָיָה", "בְכוּלֹּו", "כְזַיִת."] ∧
     (words.drop 14).take 8 = ["לִיטּוֹל", "מִקְצָתוֹ", "אֵין", "אַתְּ", "יָכוֹל", "שֶׁאֵין", "בוֹ", "כְזַיִת."]) ∧
    (feasible (m+1) m t ↔ t = m) := by
  refine ⟨by decide, ?_⟩
  unfold feasible
  omega

end Talmud.AshMinimumRemainder
