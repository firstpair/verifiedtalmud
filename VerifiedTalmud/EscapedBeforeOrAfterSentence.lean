import VerifiedTalmud.Catalog
/-! 8:6:1. The first flag marks flight after sentence was passed, the second that the lower beard grew meanwhile. Before sentence the growth of the beard frees him. After sentence he remains liable although the beard grew. -/
namespace Talmud.EscapedBeforeOrAfterSentence
open Catalog

def words : List String := ["משנה:", "בָּרַח", "עַד", "שֶׁלֹּא", "נִגְמַר", "דִּינוֹ", "וְאַחַר", "כָּךְ", "הִקִּיף", "זָקָן", "הַתַּחְתּוֹן", "פָּטוּר.", "וְאִם", "מִשֶּׁנִּגְמַר", "דִּינוֹ", "בָרַח", "וְאַחַר", "כָּךְ", "הִקִּיף", "זָקָן", "הַתַּחְתּוֹן", "חַיָיב:"]

abbrev liableForBeard (escapedAfterSentence grewBeard : Bool) : Bool := escapedAfterSentence && grewBeard

theorem textualCase (g : Bool) :
    ((words.drop 1).take 10 = ["בָּרַח", "עַד", "שֶׁלֹּא", "נִגְמַר", "דִּינוֹ", "וְאַחַר", "כָּךְ", "הִקִּיף", "זָקָן", "הַתַּחְתּוֹן"]) ∧
    (liableForBeard false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    ((words.drop 13).take 8 = ["מִשֶּׁנִּגְמַר", "דִּינוֹ", "בָרַח", "וְאַחַר", "כָּךְ", "הִקִּיף", "זָקָן", "הַתַּחְתּוֹן"]) ∧
    (liableForBeard true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EscapedBeforeOrAfterSentence
