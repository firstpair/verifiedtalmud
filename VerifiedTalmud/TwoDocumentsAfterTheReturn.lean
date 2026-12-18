import VerifiedTalmud.Catalog
/-! 10:1:1. In the return case each indicator records receipt from the corresponding man. Count only the two documents in this clause. The lack of a ketubah claim does not discharge either document. Compare with a ledger omitting the second man. -/
namespace Talmud.TwoDocumentsAfterTheReturn
open Catalog

def words : List String := ["משנה:", "הָאִשָּׁה", "שֶׁהָלַךְ", "בַּעֲלָהּ", "לִמְדִינַת", "הַיָּם", "וּבָאוּ", "וְאָמְרוּ", "לָהּ", "מֵת", "בַּעֲלֵיךְ", "נִשֵּׂאת", "וְאַחַר", "כָּךְ", "בָּא", "בַּעֲלָהּ", "תֵּצֵא", "מִזֶּה", "וּמִזֶּה", "וּצְרִיכָה", "גֵט", "מִזֶּה", "וּמִזֶּה", "וְאֵין", "לָהּ", "לא", "כְּתוּבָּה.", "וְלֹא", "פֵירוֹת", "וְלֹא", "מְזוֹנוֹת", "וְלֹא", "בְלָאוֹת", "עַל", "זֶה", "וְעַל", "זֶה.", "וְאִם", "נָטְלָה", "מִזֶּה", "וּמִזֶּה", "תַּחֲזִיר", "וְהַוְולָד", "מַמְזֵר", "מִזֶּה", "וּמִזֶּה.", "וְלֹא", "זֶה", "וְזֶה", "מִטַּמְּאִין", "לָהּ.", "וְלֹא", "זֶה", "וְזֶה", "זַכָּאִים", "לֹא", "בִמְצִיאָתָהּ", "וְלֹא", "בְמַעֲשֵׂה", "יָדֶיהָ", "וְלֹא", "בְהֵפֵר", "נְדָרֶיהָ.", "הָיְתָה", "בַת", "יִשְׂרָאֵל", "נִפְסְלָה", "מִן", "הַכְּהוּנָּה.", "וּבַת", "לֵוִי", "מִן", "הַמַּעֲשֵׂר.", "וּבַת", "כֹּהֵן", "מִן", "הַתְּרוּמָה.", "וְאֵין", "יוֹרְשָׁיו", "שֶׁל", "זֶה", "וְלֹא", "יוֹרְשָׁיו", "שֶּׁל", "זֶה", "יוֹרְשִׁין", "אֶת", "כְּתוּבָּתָהּ.", "מֵתוּ", "אָחִיו", "שֶׁל", "זֶֶה", "וְאָחִיו", "שֶׁל", "זֶה", "חוֹלְצִין", "וְלֹא", "מְיַיבְּמִין."]

abbrev pending1853 (first second : Bool) : Nat := (if first then 0 else 1) + (if second then 0 else 1)

theorem textualCase (a b : Bool) :
    ((words.drop 16).take 7 = ["תֵּצֵא", "מִזֶּה", "וּמִזֶּה", "וּצְרִיכָה", "גֵט", "מִזֶּה", "וּמִזֶּה"]) ∧
    (pending1853 a b = 1 ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 19).take 8 = ["וּצְרִיכָה", "גֵט", "מִזֶּה", "וּמִזֶּה", "וְאֵין", "לָהּ", "לא", "כְּתוּבָּה."]) ∧
    (pending1853 a true < pending1853 a b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoDocumentsAfterTheReturn
