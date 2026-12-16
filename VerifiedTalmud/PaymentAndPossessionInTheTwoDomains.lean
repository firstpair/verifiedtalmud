import VerifiedTalmud.Catalog
/-! 1:6:1. Each acquisition triggers the opposite party’s obligation. Once the first takes possession the second is bound whatever the second has received. Compare payment for Temple property with taking hold for a private acquisition. The special rule on dedication by speech is separate. -/
namespace Talmud.PaymentAndPossessionInTheTwoDomains
open Catalog

def words : List String := ["משנה:", "כָּל", "הַנַּעֲשֶׂה", "דָּמִים", "בְּאַחֵר", "כֵּיוָן", "שֶׁזָּכָה", "זֶה", "נִתְחַיַיב", "זֶה", "בַּחֲלִיפָיו.", "כֵּיצַד", "הֶחֱלִיף", "שׁוֹר", "בְּפָרָה", "אוֹ", "חֲמוֹר", "בְּשׁוֹר", "כֵּיוָן", "שֶׁזָּכָה", "זֶה", "נִתְחַיַיב", "לָזֶה", "בַּחֲלִיפָיו.", "רְשׁוּת", "הָגָּבוֹהַּ", "בְּכֶסֶף", "וּרְשׁוּת", "הַהֶדְיוֹט", "בַּחֲזָקָה.", "אֲמִירָתוֹ", "לַגָּבוֹהַּ", "כִּמְסִירָתוֹ", "לַהֶדְיוֹט."]

abbrev acquired505 (sacred paid held : Bool) := if sacred then paid else held
abbrev exchange505 (first second : Bool) := (second,first)

theorem textualCase (s : Bool) :
    ((words.drop 12).take 6 = ["הֶחֱלִיף", "שׁוֹר", "בְּפָרָה", "אוֹ", "חֲמוֹר", "בְּשׁוֹר"] ∧
     (words.drop 18).take 6 = ["כֵּיוָן", "שֶׁזָּכָה", "זֶה", "נִתְחַיַיב", "לָזֶה", "בַּחֲלִיפָיו."]) ∧
    ((exchange505 true s).2 = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p h : Bool) :
    ((words.drop 24).take 6 = ["רְשׁוּת", "הָגָּבוֹהַּ", "בְּכֶסֶף", "וּרְשׁוּת", "הַהֶדְיוֹט", "בַּחֲזָקָה."]) ∧
    (acquired505 true p h ≠ acquired505 false p h ↔ p ≠ h) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases h <;> decide

end Talmud.PaymentAndPossessionInTheTwoDomains
