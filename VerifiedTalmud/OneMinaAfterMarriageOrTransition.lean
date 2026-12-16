import VerifiedTalmud.Catalog
/-! 1:4:1. The first input records one of the three listed endings after full marriage. The pair gives the amount in minas and availability of the claim. No other basis is needed. Late means that the specified transition occurred strictly above the stated age. None means the paragraph supplies no terms for that input. -/
namespace Talmud.OneMinaAfterMarriageOrTransition
open Catalog

def words : List String := ["משנה:", "בְּתוּלָה", "אַלְמָנָה", "גְּרוּשָׁה", "וַחֲלוּצָה", "מִן", "הַנִּישּׁוּאִין", "כְּתוּבָּתָן", "מְנָה", "וְאֵין", "לָהֶן", "טַעֲנַת", "בְּתוּלִים.", "הַגִּיּוֹרֶת", "וְהַשְּׁבוּיָה", "וְהַשִּׁפְחָה", "שֶׁנִּפְדּוּ", "אוֹ", "שֶׁנִּתְגַּיְירוּ", "אוֹ", "שֶׁנִּשְׁתַּחְרְרוּ", "יְתֵירוֹת", "עַל", "שָׁלֹשׁ", "שָׁנִים", "וְיוֹם", "אֶחָד", "כְּתוּבָּתָן", "מְנָה", "וְאֵין", "לָהֶן", "טַעֲנַת", "בְּתוּלִים."]

abbrev reduced1065 (ended late : Bool) := ended || late
def terms1065 (ended late : Bool) : Option (Nat × Bool) := if reduced1065 ended late then some (1,false) else none

theorem textualCase (late : Bool) :
    ((words.drop 1).take 12 = ["בְּתוּלָה", "אַלְמָנָה", "גְּרוּשָׁה", "וַחֲלוּצָה", "מִן", "הַנִּישּׁוּאִין", "כְּתוּבָּתָן", "מְנָה", "וְאֵין", "לָהֶן", "טַעֲנַת", "בְּתוּלִים."]) ∧
    (terms1065 true late = some (1,false)) := by
  refine ⟨by decide, ?_⟩
  cases late <;> decide

theorem consequence (e l : Bool) :
    ((words.drop 13).take 20 = ["הַגִּיּוֹרֶת", "וְהַשְּׁבוּיָה", "וְהַשִּׁפְחָה", "שֶׁנִּפְדּוּ", "אוֹ", "שֶׁנִּתְגַּיְירוּ", "אוֹ", "שֶׁנִּשְׁתַּחְרְרוּ", "יְתֵירוֹת", "עַל", "שָׁלֹשׁ", "שָׁנִים", "וְיוֹם", "אֶחָד", "כְּתוּבָּתָן", "מְנָה", "וְאֵין", "לָהֶן", "טַעֲנַת", "בְּתוּלִים."]) ∧
    (terms1065 e l ≠ terms1065 e false ↔ e = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases l <;> decide

end Talmud.OneMinaAfterMarriageOrTransition
