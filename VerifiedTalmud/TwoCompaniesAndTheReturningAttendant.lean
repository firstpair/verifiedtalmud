import VerifiedTalmud.Catalog
/-! 7:13:1. Returned means reaching the attendant’s own group. Sharing the room or the central vessel is not sufficient in this model. The bride may eat turned aside. The return flag concerns the attendant only, so the contrast appears before the attendant returns. -/
namespace Talmud.TwoCompaniesAndTheReturningAttendant
open Catalog

def words : List String := ["משנה:", "שְׁתֵּי", "חֲבוּרוֹת", "שֶׁהָיוּ", "אוֹכְלוֹת", "בְּבַיִת", "אֶחָד", "אֵילּוּ", "הוֹפְכִין", "אֶת", "פְּנֵיהֶם", "הֵילָךְ", "וְאוֹכְלִין", "וְאֵילּוּ", "הוֹפְכִין", "אֶת", "פְּנֵיהֶם", "הֵילָךְ", "וְאוֹכְלִין", "וְהַמֵּיחַם", "בָּאֶמְצַע.", "וּכְשֶׁהַשַּׁמָּשׁ", "עוֹמֵד", "לִמְזוֹג", "קוֹפֵץ", "אֶת", "פִּיו", "וּמַחֲזִיר", "אֶת", "פָּנָיו", "עַד", "שֶׁמַּגִּיעַ", "אֵצֶל", "חֲבוּרָתוֹ", "וְאוֹכֵל.", "וְהַכַּלָּה", "הוֹפֶכֶת", "אֶת", "פָּנֶיהָ", "וְאוֹכֶלֶת:"]

inductive Role1161 where
  | attendant | bride
  deriving DecidableEq
open Role1161
def eat1161 (returned : Bool) : Role1161 → Bool
  | attendant => returned
  | bride => true

theorem textualCase (r : Bool) :
    ((words.drop 21).take 14 = ["וּכְשֶׁהַשַּׁמָּשׁ", "עוֹמֵד", "לִמְזוֹג", "קוֹפֵץ", "אֶת", "פִּיו", "וּמַחֲזִיר", "אֶת", "פָּנָיו", "עַד", "שֶׁמַּגִּיעַ", "אֵצֶל", "חֲבוּרָתוֹ", "וְאוֹכֵל."]) ∧
    (eat1161 r attendant = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 27).take 13 = ["וּמַחֲזִיר", "אֶת", "פָּנָיו", "עַד", "שֶׁמַּגִּיעַ", "אֵצֶל", "חֲבוּרָתוֹ", "וְאוֹכֵל.", "וְהַכַּלָּה", "הוֹפֶכֶת", "אֶת", "פָּנֶיהָ", "וְאוֹכֶלֶת:"]) ∧
    (eat1161 r bride ≠ eat1161 r attendant ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoCompaniesAndTheReturningAttendant
