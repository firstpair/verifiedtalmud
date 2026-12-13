import VerifiedTalmud.Catalog
/-! 8:1:2. Encode the five compensation schedules in the order given. The number of distinct heads in every listed schedule is exactly its announced count. The one-head award consists of humiliation alone. It is disjoint from the two- and three-head awards and shares a head with each of the two longest. -/
namespace Talmud.TheFiveCompensationSchedules
open Catalog

def words : List String := ["הלכה:", "הַחוֹבֵל", "בַּחֲבֵירוֹ", "כול׳.", "תַּנֵּי.", "הַחוֹבֵל", "בַּחֲבֵירוֹ", "חֲמִשָּׁה", "נוֹתֵן", "לוֹ", "חֲמִשָּׁה.", "אַרְבָּעָה", "נוֹתֵן", "לוֹ", "אַרְבָּעָה.", "שְׁלשָׁה", "נוֹתֵן", "לוֹ", "שְׁלשָׁה.", "שְׁנַיִם", "נוֹתֵן", "לוֹ", "שְׁנַיִם.", "אֶחָד", "נוֹתֵן", "לוֹ", "אֶחָד.", "וְהֵיכִי.", "הִכָּהוּ", "עַל", "יָדוֹ", "וּקְטָעָהּ", "נוֹתֵן", "לוֹ", "חֲמִשָּׁה.", "נֶזֶק", "צַעַר", "רִיפּוּי", "שֶׁבֶת", "וּבוֹשֶׁת.", "הִכָּהוּ", "עַל", "יָדוֹ", "וְצָבַת", "נוֹתֵן", "לוֹ", "ד̇.", "צַעַר", "רִיפּוּי", "שֶׁבֶת", "וּבוֹשֶׁת.", "הִכָּהוּ", "עַל", "רֹאשׁוֹ", "וְצָבַת", "נוֹתֵן", "לוֹ", "ג̇.", "צַעַר", "רִיפּוּי", "שֶׁבֶת.", "בְּמָקוֹם", "שֶׁאֵינוֹ", "נִרְאֶה", "נוֹתֵן", "לוֹ", "ב̇.", "צַעַר", "רִיפּוּי.", "בְּטוֹמוֹס", "שֶׁבְּיָדוֹ", "נוֹתֵן", "לוֹ", "א̇.", "בּוֹשֶׁת."]

inductive Head where
 | damage | pain | treatment | time | shame
 deriving DecidableEq
open Head
def schedule : Nat → List Head
 | 5 => [damage,pain,treatment,time,shame]
 | 4 => [pain,treatment,time,shame]
 | 3 => [pain,treatment,time]
 | 2 => [pain,treatment]
 | 1 => [shame]
 | _ => []

theorem textualCase (n : Fin 5) :
    ((words.drop 35).take 5 = ["נֶזֶק", "צַעַר", "רִיפּוּי", "שֶׁבֶת", "וּבוֹשֶׁת."] ∧
     (words.drop 36).take 4 = ["צַעַר", "רִיפּוּי", "שֶׁבֶת", "וּבוֹשֶׁת."] ∧
     (words.drop 58).take 3 = ["צַעַר", "רִיפּוּי", "שֶׁבֶת."] ∧
     (words.drop 67).take 2 = ["צַעַר", "רִיפּוּי."] ∧
     (words.drop 74).take 1 = ["בּוֹשֶׁת."]) ∧
    ((schedule (n.val + 1)).length = n.val + 1 ∧ (schedule (n.val + 1)).Nodup) := by
  refine ⟨by decide, ?_⟩
  revert n; decide

theorem consequence  :
    ((words.drop 61).take 6 = ["בְּמָקוֹם", "שֶׁאֵינוֹ", "נִרְאֶה", "נוֹתֵן", "לוֹ", "ב̇."] ∧
     (words.drop 69).take 6 = ["בְּטוֹמוֹס", "שֶׁבְּיָדוֹ", "נוֹתֵן", "לוֹ", "א̇.", "בּוֹשֶׁת."]) ∧
    ((∀ x ∈ schedule 1, x ∉ schedule 2 ∧ x ∉ schedule 3) ∧ (∃ x ∈ schedule 1, x ∈ schedule 4 ∧ x ∈ schedule 5)) := by
  refine ⟨by decide, ?_⟩
  simp [schedule]

end Talmud.TheFiveCompensationSchedules
