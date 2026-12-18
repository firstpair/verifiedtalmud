import VerifiedTalmud.Catalog
/-! 5:1:4. Use the individual’s level handful as capacity. Read full as a lower bound and within the hand as an upper bound. Model wiping as reducing an overfilled amount to capacity without adding anything. -/
namespace Talmud.AHandfulBetweenTwoExtremes
open Catalog

def words : List String := ["מְלֹא", "קוּמְצוֹ.", "יָכוֹל", "מְלֹא", "קוּמְצוֹ", "מְבוֹרָץ.", "תַּלְמוּד", "לוֹמַר", "בְּקֻמְצוֹ.", "אִי", "בְּקֻמְצוֹ", "יָכוֹל", "יִקְמוֹץ", "בְּרָאשֵׁי", "אֶצְבְּעֹתָיו.", "תַּלְמוּד", "לוֹמַר", "מְלֹא", "קוּמְצוֹ.", "הָא", "כֵיצַד.", "חוֹפֶה", "אֶת", "פַּס", "יָדוֹ", "בַּמַּחֲבַת", "וּבְמַרְחֶשֶׁת", "וּמוֹחֵק", "בְּאֶצְבָּעוֹ", "מִלְּמַעֲלָן", "לְמַטָּן."]

abbrev full1863 (cap amount : Nat) := cap ≤ amount ∧ amount ≤ cap

theorem textualCase (c n : Nat) :
    ((words.drop 2).take 4 = ["יָכוֹל", "מְלֹא", "קוּמְצוֹ", "מְבוֹרָץ."] ∧
     (words.drop 9).take 6 = ["אִי", "בְּקֻמְצוֹ", "יָכוֹל", "יִקְמוֹץ", "בְּרָאשֵׁי", "אֶצְבְּעֹתָיו."]) ∧
    (full1863 c n ↔ n = c) := by
  refine ⟨by decide, ?_⟩
  unfold full1863
  omega

theorem consequence (c n : Nat) :
    ((words.drop 27).take 4 = ["וּמוֹחֵק", "בְּאֶצְבָּעוֹ", "מִלְּמַעֲלָן", "לְמַטָּן."]) ∧
    (full1863 c (min n c) ↔ c ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold full1863
  omega

end Talmud.AHandfulBetweenTwoExtremes
