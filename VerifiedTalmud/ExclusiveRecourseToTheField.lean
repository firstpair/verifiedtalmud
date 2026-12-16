import VerifiedTalmud.Catalog
/-! 10:1:6. Payment from this field permits the reported sale under either answer to the separate dispute. The buyer still bears risk. The sole-source clause is disputed. Keep both possible answers to the sale question open. -/
namespace Talmud.ExclusiveRecourseToTheField
open Catalog

def words : List String := ["תַּנֵּי", "הַכּוֹתֵב", "שָׂדֶה", "אֻפּוֹתֵיקֵי", "לְאִשָּׁה", "בִּכְתוּבָתָהּ", "וּלְבַעַל", "חוֹב", "בְּחוֹבוֹ", "מְכָרָהּ", "הֲרֵי", "זוֹ", "מְכוּרָה", "וְהַלּוֹקֵחַ", "יָחוּשׁ", "לְעַצְמוֹ.", "מַתְנִיתָא", "בְּשֶׁאָמַר", "לָהּ", "יְהֵא", "לָךְ", "פֵּירָעוֹן", "מִזּוֹ.", "מַה", "פְלִיגִין", "בִּשֶׁאָמַר", "לָהּ", "לֹא", "יְהֵא", "לָךְ", "פֵּירָעוֹן", "אֶלָּא", "מִזּוֹ."]

abbrev sale430 (exclusive answer : Bool) := !exclusive || answer

theorem textualCase (a : Bool) :
    ((words.drop 9).take 7 = ["מְכָרָהּ", "הֲרֵי", "זוֹ", "מְכוּרָה", "וְהַלּוֹקֵחַ", "יָחוּשׁ", "לְעַצְמוֹ."] ∧
     (words.drop 19).take 4 = ["יְהֵא", "לָךְ", "פֵּירָעוֹן", "מִזּוֹ."]) ∧
    (sale430 false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (e : Bool) :
    ((words.drop 23).take 10 = ["מַה", "פְלִיגִין", "בִּשֶׁאָמַר", "לָהּ", "לֹא", "יְהֵא", "לָךְ", "פֵּירָעוֹן", "אֶלָּא", "מִזּוֹ."]) ∧
    (sale430 e true ≠ sale430 e false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ExclusiveRecourseToTheField
