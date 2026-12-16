import VerifiedTalmud.Catalog
/-! 2:3:1. Risk means theft for produce and spoilage in the steeping pool for flax. Compare the cases when neither task was deliberately scheduled. Test only the rescue permission of this mishna. Deliberately leaving the work for the festival defeats it in both cases. -/
namespace Talmud.SavingProduceAndFlaxDuringTheFestival
open Catalog

def words : List String := ["משנה:", "מַכְנִיס", "אָדָם", "פֵּירוֹתָיו", "מִפְּנֵי", "הַגַּנָּבִים", "וְשׁוֹלֶה", "פִשְׁתָּנוֹ", "מִן", "הַמִּשְׁרָה", "בִּשְׁבִיל", "שֶׁלֹּא", "תֹאבַד", "וּבִלְבַד", "שֶׁלֹּא", "יְכַוֵּוין", "אֶת", "מְלַאכְתּוֹ", "בַמּוֹעֵד.", "וְכוּלָּן", "אִם", "כִּוְונוּ", "אֶת", "מְלַאכְתָּן", "בַּמּוֹעֵד", "יֹאבֵדוּ:"]

abbrev rescue1124 (risk scheduled : Bool) := risk && !scheduled

theorem textualCase (theft spoil : Bool) :
    ((words.drop 1).take 18 = ["מַכְנִיס", "אָדָם", "פֵּירוֹתָיו", "מִפְּנֵי", "הַגַּנָּבִים", "וְשׁוֹלֶה", "פִשְׁתָּנוֹ", "מִן", "הַמִּשְׁרָה", "בִּשְׁבִיל", "שֶׁלֹּא", "תֹאבַד", "וּבִלְבַד", "שֶׁלֹּא", "יְכַוֵּוין", "אֶת", "מְלַאכְתּוֹ", "בַמּוֹעֵד."]) ∧
    (rescue1124 theft false ≠ rescue1124 spoil false ↔ theft ≠ spoil) := by
  refine ⟨by decide, ?_⟩
  cases theft <;> cases spoil <;> decide

theorem consequence (theft spoil : Bool) :
    ((words.drop 13).take 13 = ["וּבִלְבַד", "שֶׁלֹּא", "יְכַוֵּוין", "אֶת", "מְלַאכְתּוֹ", "בַמּוֹעֵד.", "וְכוּלָּן", "אִם", "כִּוְונוּ", "אֶת", "מְלַאכְתָּן", "בַּמּוֹעֵד", "יֹאבֵדוּ:"]) ∧
    ((rescue1124 theft true || rescue1124 spoil true) = false) := by
  refine ⟨by decide, ?_⟩
  cases theft <;> cases spoil <;> decide

end Talmud.SavingProduceAndFlaxDuringTheFestival
