import VerifiedTalmud.Catalog
/-! 8:9:1. The numbers are the courtyard’s size in cubits and the sump’s capacity in seah. A small courtyard needs a sump of two seah. The flag marks the view of Rebbi Eliezer ben Jacob, left unnamed because two tannaim share that name; the Sages forbid it. The sewer must be covered for four cubits. -/
namespace Talmud.SumpForASmallCourtyard
open Catalog

def words : List String := ["משנה:", "חָצֵר", "שֶׁהִיא", "פְחוּתָה", "מֵאַרְבַּע", "אַמּוֹת", "אֵין", "שׁוֹפְכִין", "לְתוֹכָהּ", "מַיִם", "בַּשַּׁבָּת", "אֶלָּא", "אִם", "כֵּן", "עָשׁוּ", "לָהּ", "עוּקָה", "מַחֲזֶקֶת", "סָאתַיִם", "מִן", "הַנֶּקֶב", "מִלְּמַטָּן", "בֵּין", "מִבִּפְנִים", "בֵּין", "מִבַּחוּץ", "אֶלָּא", "שֶׁמִּבַּחוּץ", "צָרִיךְ", "לִקְמוֹר", "וּמִבִּפְנִים", "אֵינוֹ", "צָרִיךְ", "לִקְמוֹר:", "רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב", "אוֹמֵר", "בִּיב", "שֶׁהוּא", "קָמוּר", "אַרְבַּע", "אַמּוֹת", "בִּרְשׁוּת", "הָרַבִּים", "שׁוֹפְכִין", "לְתוֹכוֹ", "מַיִם", "בַּשַּׁבָּת.", "וַחֲכָמִים", "אוֹמְרִים", "אֲפִילּוּ", "גַג", "אוֹ", "חָצֵר", "מֵאָה", "אַמָּה", "לֹא", "יִשְׁפֹּךְ", "עַל", "פְּנֵי", "הַבִּיב", "אֲבָל", "שׁוֹפֵךְ", "הוּא", "עַל", "הַגַּג", "וְהֵן", "יוֹרְדִין", "לַבִּיב.", "הֶחָצֵר", "וְהָאֶכְסֶדְרָא", "מִצְטָרְפִין", "בְּאַרְבַּע", "אַמּוֹת:", "שְׁתֵּי", "דִיַיְטוֹת", "זוֹ", "כְנֶגֶד", "זוֹ", "מִקְצָתָן", "עָשׂוּ", "עוּקָה", "וּמִקְצָתָן", "לֹא", "עָשׂוּ", "עוּקָה", "אֶת", "שֶׁעָשׂוּ", "עוּקָה", "מוּתָּרִין", "וְאֶת", "שֶׁלֹּא", "עָשׂוּ", "עוּקָה", "אֲסוּרִין:"]

abbrev mayPour (courtyardCubits sumpSeah : Nat) : Bool := decide (4 ≤ courtyardCubits) || decide (2 ≤ sumpSeah)
abbrev sewerOk (permissiveView : Bool) (coveredCubits : Nat) : Bool := permissiveView && decide (4 ≤ coveredCubits)

theorem textualCase  :
    ((words.drop 1).take 10 = ["חָצֵר", "שֶׁהִיא", "פְחוּתָה", "מֵאַרְבַּע", "אַמּוֹת", "אֵין", "שׁוֹפְכִין", "לְתוֹכָהּ", "מַיִם", "בַּשַּׁבָּת"]) ∧
    (mayPour 3 0 = false ∧ mayPour 3 2 = true ∧ mayPour 4 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 11 = ["בִּיב", "שֶׁהוּא", "קָמוּר", "אַרְבַּע", "אַמּוֹת", "בִּרְשׁוּת", "הָרַבִּים", "שׁוֹפְכִין", "לְתוֹכוֹ", "מַיִם", "בַּשַּׁבָּת."]) ∧
    (sewerOk true 4 = true ∧ sewerOk true 3 = false ∧ sewerOk false 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SumpForASmallCourtyard
