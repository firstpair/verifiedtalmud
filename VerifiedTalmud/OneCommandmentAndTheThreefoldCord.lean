import VerifiedTalmud.Catalog
/-! 1:9:1. Treat keeping one commandment as the stated premise without settling its interpretation. Model the two textual promises, without predicting individual experience. Follow the aligned reading of derekh eretz as a trade. None marks silence about intermediate combinations. -/
namespace Talmud.OneCommandmentAndTheThreefoldCord
open Catalog

def words : List String := ["משנה:", "כָּל", "הָעוֹשֶׂה", "מִצְוָה", "אַחַת", "מְטִיבִין", "לוֹ", "וּמַאֲרִיכִין", "אֶת", "יָמָיו", "וְנוֹחֵל", "אֶת", "הָאָרֶץ.", "וְכָל", "שֶׁאֵינוֹ", "עוֹשֶׂה", "מִצְוָה", "אַחַת", "אֵין", "מְטִיבִין", "לוֹ", "וְאֵין", "מַאֲרִיכִין", "אֶת", "יָמָיו", "וְאֵינוֹ", "נוֹחֵל", "אֶת", "הָאָרֶץ.", "וְכָל", "שֶׁאֵינוֹ", "לֹא", "בַמִּקְרָא", "וְלֹא", "בַמִּשְׁנָה", "וְלֹא", "בְדֶרֶךְ", "אֶרֶץ", "אֵין", "זֶה", "מִן", "הִיִּשׁוּב", "וְהַמַחֲזִיק", "בִּשְׁלָשְׁתָּן", "עָלָיו", "הַכָּתוּב", "אוֹמֵר", "וְהַחוּט", "הַמְשׁוּלָּשׁ", "לֹא", "בִמהֵרָה", "יִנָּתֵק."]

abbrev promises1082 (keeps : Bool) := (keeps, keeps, keeps)
def cord1082 (scripture mishna trade : Bool) : Option Bool := if scripture && mishna && trade then some true else if scripture || mishna || trade then none else some false

theorem textualCase (k : Bool) :
    ((words.drop 1).take 12 = ["כָּל", "הָעוֹשֶׂה", "מִצְוָה", "אַחַת", "מְטִיבִין", "לוֹ", "וּמַאֲרִיכִין", "אֶת", "יָמָיו", "וְנוֹחֵל", "אֶת", "הָאָרֶץ."] ∧
     (words.drop 13).take 16 = ["וְכָל", "שֶׁאֵינוֹ", "עוֹשֶׂה", "מִצְוָה", "אַחַת", "אֵין", "מְטִיבִין", "לוֹ", "וְאֵין", "מַאֲרִיכִין", "אֶת", "יָמָיו", "וְאֵינוֹ", "נוֹחֵל", "אֶת", "הָאָרֶץ."]) ∧
    ((promises1082 k).1 = (promises1082 k).2.1 ∧ (promises1082 k).2.1 = (promises1082 k).2.2 ∧ (promises1082 k).1 = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (s m t : Bool) :
    ((words.drop 29).take 23 = ["וְכָל", "שֶׁאֵינוֹ", "לֹא", "בַמִּקְרָא", "וְלֹא", "בַמִּשְׁנָה", "וְלֹא", "בְדֶרֶךְ", "אֶרֶץ", "אֵין", "זֶה", "מִן", "הִיִּשׁוּב", "וְהַמַחֲזִיק", "בִּשְׁלָשְׁתָּן", "עָלָיו", "הַכָּתוּב", "אוֹמֵר", "וְהַחוּט", "הַמְשׁוּלָּשׁ", "לֹא", "בִמהֵרָה", "יִנָּתֵק."]) ∧
    (cord1082 s m t = none ↔ s ≠ m ∨ m ≠ t) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> cases t <;> decide

end Talmud.OneCommandmentAndTheThreefoldCord
