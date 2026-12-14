import VerifiedTalmud.Catalog
/-! 8:3:3. The flags mark the seizing, the wife of the court marshal, and a blow struck with the court’s permission. The baraitot are reconciled: the exclusion applies when the marshal struck with permission, the inclusion when he struck without it. Liability under “she reached out with her hand” arises only from the seizing itself. -/
namespace Talmud.MarshalWifeWhoSeizes
open Catalog

def words : List String := ["תַּנֵּי.", "וְשָׁלְחָה", "יָדָהּ.", "וְלֹא", "אֵשֶׁת", "שְׁלִיחַ", "בֵּית", "דִּין.", "תַּנַּיֵי", "חוֹרָן", "תַנֵּי.", "וְשָׁלְחָה", "יָדָהּ.", "לְרַבּוֹת", "אֵשֶׁת", "שְׁלִיחַ", "בֵּית", "דִּין.", "מָאן", "דָּמַר.", "וְשָׁלְחָה", "יָדָהּ.", "וְלֹא", "אֵשֶׁת", "שְׁלִיחַ", "בֵּית", "דִּין.", "בְּשֶׁהִכָּהוּ", "בִּרְשׁוּת.", "מָאן", "דָּמַר.", "לְרַבּוֹת", "אֵשֶׁת", "שְׁלִיחַ", "בֵּית", "דִּין.", "בְּשֶׁהִכָּהוּ", "שֶׁלֹּא", "בִרְשׁוּת.", "תַּנֵּי.", "לֹא", "אֵשֶׁת", "שְׁנַיִם."]

abbrev mustPay (seized marshalWife struckWithPermission : Bool) := seized && !(marshalWife && struckWithPermission)

theorem textualCase (m : Bool) :
    ((words.drop 3).take 5 = ["וְלֹא", "אֵשֶׁת", "שְׁלִיחַ", "בֵּית", "דִּין."]) ∧
    (mustPay true true true = false ∧ mustPay true m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m p : Bool) :
    ((words.drop 13).take 5 = ["לְרַבּוֹת", "אֵשֶׁת", "שְׁלִיחַ", "בֵּית", "דִּין."]) ∧
    (mustPay false m p = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

end Talmud.MarshalWifeWhoSeizes
