import VerifiedTalmud.Catalog
/-! 3:1:8. During the delay the first has custody and the second the monetary interest. The first two fields apply each criterion separately. The last two fields allow either ground or require both grounds respectively. -/
namespace Talmud.FourReadingsDuringTheThirtyDays
open Catalog

def words : List String := ["הֵי", "לָךְ", "כֶּסֶף", "זֶה", "שֶׁיִּקָּנֶה", "לִי", "עַבְדָּךְ", "לְאַחַר", "שְׁלֹשִׁים.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "הָרִאשׁוֹן", "בְּיוֹם", "וּבְיוֹמַיִים.", "וְאִית", "תַּנָּיֵי", "תַנֵּי.", "הַשֵּׁינִי", "בְּיוֹם", "וּבְיוֹמַיִים.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "זֶה", "וָזֶה", "אֵינוֹ", "בְּיוֹם", "וּבְיוֹמַיִים.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "זֶה", "וָזֶה", "בְּיוֹם", "וּבְיוֹמַיִים.", "מָאָן", "דָּמַר.", "הָרִאשׁוֹן", "בְּיוֹם", "וּבְיוֹמַיִים.", "וּמֵת", "תַּחַת", "יָדוֹ.", "מָאן", "דְּאָמַר.", "הַשֵּׁינִי", "בְּיוֹם", "וּבְיוֹמַיִים.", "כִּי", "כַסְפּוֹ", "הוּא.", "מָאן", "דְּאָמַר.", "זֶה", "וָזֶה", "בְּיוֹם", "וּבְיוֹמַיִים.", "הָרִאשׁוֹן", "וּמֵת", "תַּחַת", "יָדוֹ.", "הַשֵּׁינִי", "כִּי", "כַסְפּוֹ", "הוּא.", "מָאן", "דְּאָמַר.", "זֶה", "וָזֶה", "אֵינוֹ", "בְּיוֹם", "וּבְיוֹמַיִים.", "הָרִאשׁוֹן", "שֶׁאֵינוֹ", "כַסְפּוֹ", "וְהַשֵּׁנִי", "אֵינוֹ", "מֵת", "תַּחַת", "יָדוֹ."]

abbrev readings369 (custody money : Bool) := (custody, money, custody || money, custody && money)

theorem textualCase  :
    ((words.drop 9).take 6 = ["אִית", "תַּנָּיֵי", "תַנֵּי.", "הָרִאשׁוֹן", "בְּיוֹם", "וּבְיוֹמַיִים."] ∧
     (words.drop 15).take 6 = ["וְאִית", "תַּנָּיֵי", "תַנֵּי.", "הַשֵּׁינִי", "בְּיוֹם", "וּבְיוֹמַיִים."]) ∧
    ((readings369 true false).1 = true ∧ (readings369 false true).2.1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 58).take 8 = ["הָרִאשׁוֹן", "וּמֵת", "תַּחַת", "יָדוֹ.", "הַשֵּׁינִי", "כִּי", "כַסְפּוֹ", "הוּא."] ∧
     (words.drop 73).take 8 = ["הָרִאשׁוֹן", "שֶׁאֵינוֹ", "כַסְפּוֹ", "וְהַשֵּׁנִי", "אֵינוֹ", "מֵת", "תַּחַת", "יָדוֹ."]) ∧
    ((readings369 true false).2.2 = (true,false) ∧ (readings369 false true).2.2 = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourReadingsDuringTheThirtyDays
