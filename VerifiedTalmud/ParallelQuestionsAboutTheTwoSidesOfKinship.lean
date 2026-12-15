import VerifiedTalmud.Catalog
/-! 3:6:2–5. Read the list in textual order from brother to paternal uncle to maternal uncle. The order describes enumeration rather than degrees of remoteness. The affinal series changes the type of relative while retaining the same succession of sides and the repeated explanation concerning descendants by marriage. -/
namespace Talmud.ParallelQuestionsAboutTheTwoSidesOfKinship
open Catalog

def paragraph2 : List String := ["הלכה:", "אֵילּוּ", "הֵן", "הַקְּרוֹבִין", "כול׳.", "מִכֵּיוָן", "דְּתַנִּינָן", "אָחִיו", "מַה", "צוֹרְכָה", "לְמִיתְנֵי", "אֲחִי", "אָבִיו.", "לוֹמַר", "בְּנוֹ", "וְחַתְנוֹ", "שֶׁל", "חָתָן."]
def paragraph3 : List String := ["אֲחִי", "אָבִיו.", "מִכֵּיוָן", "דְּתַנִּינָן", "אֲחִי", "אָבִיו", "מַה", "צוֹרְכָה", "לְמִיתְנֵי", "אֲחִי", "אִמּוֹ.", "לוֹמַר", "בְּנוֹ", "וְחַתְנוֹ", "שֶׁל", "חָתָן."]
def paragraph4 : List String := ["אֲחִי", "אִמּוֹ.", "מִכֵּיוָן", "דְּתַנִּינָן", "בַּעַל", "אֲחוֹתוֹ", "מַה", "צוֹרְכָה", "לְמִיתְנֵי", "בַּעַל", "אֲחוֹת", "אָבִיו.", "לוֹמַר", "בְּנוֹ", "וְחַתְנוֹ", "שֶׁלְּחָתָן."]
def paragraph5 : List String := ["בַּעַל", "אֲחוֹת", "אָבִיו.", "מִכֵּיוָן", "דְּתַנִּינָן", "בַּעַל", "אֲחוֹת", "אָבִיו.", "מַה", "צוֹרְכָה", "לְמִיתְנֵי", "בַּעַל", "אֲחוֹת", "אִמּוֹ.", "לוֹמַר", "בְּנוֹ", "וְחַתְנוֹ", "שֶׁלְּחָתָן."]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
inductive Side where | sibling | paternal | maternal deriving DecidableEq
open Side
abbrev stepSide : Side → Option Side | sibling => some paternal | paternal => some maternal | maternal => none
abbrev nextEntry (byMarriage : Bool) (s : Side) := (byMarriage, stepSide s)

theorem textualCase  :
    ((words.drop 5).take 8 = ["מִכֵּיוָן", "דְּתַנִּינָן", "אָחִיו", "מַה", "צוֹרְכָה", "לְמִיתְנֵי", "אֲחִי", "אָבִיו."] ∧
     (words.drop 24).take 5 = ["מַה", "צוֹרְכָה", "לְמִיתְנֵי", "אֲחִי", "אִמּוֹ."]) ∧
    (nextEntry false sibling = (false,some paternal) ∧ nextEntry false paternal = (false,some maternal)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Side) :
    ((words.drop 36).take 10 = ["מִכֵּיוָן", "דְּתַנִּינָן", "בַּעַל", "אֲחוֹתוֹ", "מַה", "צוֹרְכָה", "לְמִיתְנֵי", "בַּעַל", "אֲחוֹת", "אָבִיו."] ∧
     (words.drop 58).take 6 = ["מַה", "צוֹרְכָה", "לְמִיתְנֵי", "בַּעַל", "אֲחוֹת", "אִמּוֹ."] ∧
     (words.drop 64).take 4 = ["לוֹמַר", "בְּנוֹ", "וְחַתְנוֹ", "שֶׁלְּחָתָן."]) ∧
    ((nextEntry true s).2 = (nextEntry false s).2 ∧ nextEntry true s ≠ nextEntry false s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ParallelQuestionsAboutTheTwoSidesOfKinship
