import VerifiedTalmud.Catalog
/-! 3:7:10. Jehudi read three or four verses; at the fifth, the verse about her sins, the king cut the scroll. The first flag marks witnessing the burning, the second tearing one’s garments. The verse faults those who saw it and did not tear. -/
namespace Talmud.TearingForTheBurnedScroll
open Catalog

def words : List String := ["עַל", "שְׂרֵיפַת", "הַתּוֹרָה", "מְנַיִין.", "וַיְהִי", "כִּקְרוֹא", "יְהוּדִי", "שָׁלשׁ", "דְּלָתוֹת", "וְאַרְבָּעָה.", "מָהוּ", "שָׁלשׁ", "דְּלָתוֹת", "וְאַרְבָּעָה.", "תְּלַת", "אַרְבַּע", "פְּסִיקָן.", "כֵּיוָן", "שְׁהִגִּיעוּ", "לְפָסוּק", "הַחֲמִישִּׁי", "כִּי", "יי", "הוֹגָהּ", "עַל", "רֹב", "פְּשָׁעֶיהָ", "מִיַּד", "יִקְרָעֶהָ", "בְּתַעַר", "הַסּוֹפֵר", "וְהַשְׁלֵךְ", "וגו׳.", "וְלֹא", "פָחֲדוּ", "וְלֹא", "קָרְעוּ", "אֶת", "בִּגְדֵיהֶם."]

abbrev cutOff (versesRead : Nat) : Bool := decide (5 ≤ versesRead)
abbrev obligationMet (heardBurning tore : Bool) : Bool := !heardBurning || tore

def inPassage (p : Person) : Bool :=
  if p = «q18191849» then decide ((words.drop 4).take 3 = ["וַיְהִי", "כִּקְרוֹא", "יְהוּדִי"]) else
  false

theorem textualCase  :
    (inPassage «q18191849» = true ∧
     (words.drop 14).take 3 = ["תְּלַת", "אַרְבַּע", "פְּסִיקָן."]) ∧
    (cutOff 4 = false ∧ cutOff 5 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «q18191849» = true ∧
     (words.drop 33).take 6 = ["וְלֹא", "פָחֲדוּ", "וְלֹא", "קָרְעוּ", "אֶת", "בִּגְדֵיהֶם."]) ∧
    (obligationMet true false = false ∧ obligationMet true true = true ∧ obligationMet false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TearingForTheBurnedScroll
