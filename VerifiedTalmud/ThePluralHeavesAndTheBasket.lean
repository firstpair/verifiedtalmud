import VerifiedTalmud.Catalog
/-! 2:1:2. The basket identifies first fruits as the second category. The three candidates include the alternative reading about sacrifices that the discussion rejects. The final questions appear at the start of the next English paragraph. For this objection alone count each sanction as a separate death and allow at most one. With excision already counted, an additional death exceeds that bound. -/
namespace Talmud.ThePluralHeavesAndTheBasket
open Catalog

def words : List String := ["הלכה:", "הַתְּרוּמָה", "וְהַבִּיכּוּרִין", "כול׳.", "כְּתִיב", "וַאֲנִי", "הִנֵּה", "נָתַתִּי", "לְךָ", "אֶת", "מִשְׁמֶרֶת", "תְּרוּמוֹתָיי.", "שְׁתֵי", "תְרוּמוֹת", "הַתְּרוּמָה", "וְהַבִּכּוּרִין.", "תְּרוּמָה", "דִכְתִיב", "וְלֹא", "יִשְׂאוּ", "עָלָיו", "חֵטְא", "וּמֵתוּ", "בוֹ", "כִּי", "יְחַלְלוּהוּ.", "הַבִּיכּוּרִים", "דִּכְתִיב", "וַהֲבֵאתֶם", "שָׁמָּה", "עוֹלוֹתֵיכֶם", "אֵילּוּ", "הַבִּיכּוּרִים", "דִּכְתִיב", "וְלָקַח", "הַכֹּהֶן", "הַטֶּנֶא", "מִיָּדֶךָ.", "אוֹ", "נֹאמַר", "בַּקֳּדָשִׁים", "הַכָּתוּב", "מְדַבֵּר.", "כְּבָר", "כְּתִיב", "כָּרֵת", "בַּקֳּדָשִׁים.", "וִיהֵא", "מִיתָה", "וְכָרֵת", "בַּקֳּדָשִׁים.", "וְכִי", "יֵשׁ", "מֵת", "וְחוֹזֵר", "וּמֵת."]

inductive Kind1023 where
  | heave | firstFruits | sacrifices
  deriving DecidableEq
open Kind1023
def covered1023 : Kind1023 → Bool
  | sacrifices => false
  | _ => true
abbrev penalties1023 (death excision : Bool) : Nat := (if death then 1 else 0) + (if excision then 1 else 0)

theorem textualCase (k : Kind1023) :
    ((words.drop 12).take 4 = ["שְׁתֵי", "תְרוּמוֹת", "הַתְּרוּמָה", "וְהַבִּכּוּרִין."] ∧
     (words.drop 34).take 4 = ["וְלָקַח", "הַכֹּהֶן", "הַטֶּנֶא", "מִיָּדֶךָ."]) ∧
    (covered1023 k = true ↔ k = heave ∨ k = firstFruits) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (d : Bool) :
    ((words.drop 43).take 4 = ["כְּבָר", "כְּתִיב", "כָּרֵת", "בַּקֳּדָשִׁים."] ∧
     (words.drop 47).take 9 = ["וִיהֵא", "מִיתָה", "וְכָרֵת", "בַּקֳּדָשִׁים.", "וְכִי", "יֵשׁ", "מֵת", "וְחוֹזֵר", "וּמֵת."]) ∧
    (penalties1023 d true ≤ 1 ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ThePluralHeavesAndTheBasket
