import VerifiedTalmud.Catalog
/-! 3:2:1. Assume actual payment of the stipulated amount. Number the thirty available days from one through thirty. Read יש לי as possession, despite the English wording about owing. Compare an owner who shows the sum on the banking table with one who shows it in the accepted manner. -/
namespace Talmud.PaymentWithinThirtyAndShowingFunds
open Catalog

def words : List String := ["משנה:", "הָאוֹמֵר", "לָאִשָּׁה", "הֲרֵי", "אַתְּ", "מְקוּדֶּשֶׁת", "לִי", "עַל", "מְנָת", "שֶׁאֶתֶּן", "לָךְ", "מָאתַיִם", "זוּז", "הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת", "וְהוּא", "יִתֵּן.", "עַל", "מְנָת", "שֶׁאֶתֶּן", "לֵיךְ", "מִיכָּן", "וְעַד", "שְׁלֹשִׁים", "יוֹם", "נָתַן", "לָהּ", "בְּתוֹךְ", "שְׁלֹשִׁים", "יוֹם", "מְקוּדֶּשֶׁת", "וְאִם", "לָאו", "אֵינָהּ", "מְקוּדֶּשֶׁת.", "עַל", "מְנָת", "שֶׁיֵּשׁ", "לִי", "מָאתַיִם", "זוּז", "הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת", "וְיֵשׁ", "לוֹ.", "עַל", "מְנָת", "שֶׁאֶרְאֵךְ", "מָאתַיִם", "זוּז", "הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת", "וְיַרְאֶנָּהּ.", "וְאִם", "הֶרְאָהּ", "עַל", "שּׁוּלְחָנוֹ", "אֵינָהּ", "מְקוּדֶּשֶׁת."]

abbrev timely1086 (day : Nat) := 1 ≤ day ∧ day ≤ 30
abbrev showing1086 (shown bank : Bool) := shown && !bank

theorem textualCase (d : Nat) :
    ((words.drop 18).take 18 = ["עַל", "מְנָת", "שֶׁאֶתֶּן", "לֵיךְ", "מִיכָּן", "וְעַד", "שְׁלֹשִׁים", "יוֹם", "נָתַן", "לָהּ", "בְּתוֹךְ", "שְׁלֹשִׁים", "יוֹם", "מְקוּדֶּשֶׁת", "וְאִם", "לָאו", "אֵינָהּ", "מְקוּדֶּשֶׁת."]) ∧
    (timely1086 d ∧ ¬ timely1086 (d+1) ↔ d = 30) := by
  refine ⟨by decide, ?_⟩
  unfold timely1086
  omega

theorem consequence (owns bank : Bool) :
    ((words.drop 36).take 11 = ["עַל", "מְנָת", "שֶׁיֵּשׁ", "לִי", "מָאתַיִם", "זוּז", "הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת", "וְיֵשׁ", "לוֹ."] ∧
     (words.drop 47).take 15 = ["עַל", "מְנָת", "שֶׁאֶרְאֵךְ", "מָאתַיִם", "זוּז", "הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת", "וְיַרְאֶנָּהּ.", "וְאִם", "הֶרְאָהּ", "עַל", "שּׁוּלְחָנוֹ", "אֵינָהּ", "מְקוּדֶּשֶׁת."]) ∧
    ((owns = true ∧ showing1086 true bank = false) ↔ owns = true ∧ bank = true) := by
  refine ⟨by decide, ?_⟩
  cases owns <;> cases bank <;> decide

end Talmud.PaymentWithinThirtyAndShowingFunds
