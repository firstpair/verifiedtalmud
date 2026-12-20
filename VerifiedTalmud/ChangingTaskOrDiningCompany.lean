import VerifiedTalmud.Catalog
/-! 2:3:3. Use task identifiers and a separate dining group. The first coordinate concerns the utensils, and the second concerns the diner. Interchanging the former and intended tasks leaves both coordinates unchanged. Test only the two festival situations listed. The change of company may occur without a change of work. -/
namespace Talmud.ChangingTaskOrDiningCompany
open Catalog

def words : List String := ["כֵּיצַד", "מִגָּב", "לְגַב.", "רָצָה", "לַעֶשׂוֹת", "עִיסָּתוֹ", "עַל", "גַּבֵּי", "גִיתּוֹ.", "אוֹ", "גִיתּוֹ", "עַל", "גַּבֵּי", "עִיסָּתוֹ.", "מַטְבִּיל", "אֶת", "כֵּלָיו.", "כֵּיצַד", "מֵחֲבוּרָה", "לַחֲבוּרָה.", "הָיָה", "אוֹכֵל", "עִם", "חֲבוּרָה", "זוֹ", "וְנִמְלָךְ", "לוֹכַל", "עִם", "חֲבוּרָה", "אֶחֶרֶת.", "טוֹבֵל."]
def context2s3p1 : List String := ["משנה:", "וְשָׁוִין", "שֶׁמַּשִּׁיקִין", "אֶת", "הַמַּיִם", "בִּכְלִי", "אֶבֶן", "לְטַַהֲרָן", "אֲבָל", "לֹא", "מַטְבִּילִין.", "מַטְבִּילִין", "מִגַּב", "לְגַב", "וּמֵחֲבוּרָה", "לַחֲבוּרָה", "בְיוֹם", "טוֹב:"]


def immersions (oldTask newTask oldCompany newCompany : Nat) :=
  (decide (oldTask ≠ newTask), decide (oldCompany ≠ newCompany))

theorem bothDirections (a b x y : Nat) :
    ((context2s3p1.drop 11).take 7 = ["מַטְבִּילִין", "מִגַּב", "לְגַב", "וּמֵחֲבוּרָה", "לַחֲבוּרָה", "בְיוֹם", "טוֹב:"] ∧
     (words.drop 3).take 14 = ["רָצָה", "לַעֶשׂוֹת", "עִיסָּתוֹ", "עַל", "גַּבֵּי", "גִיתּוֹ.", "אוֹ", "גִיתּוֹ", "עַל", "גַּבֵּי", "עִיסָּתוֹ.", "מַטְבִּיל", "אֶת", "כֵּלָיו."]) ∧
    (immersions a b x y = immersions b a x y) := by
  refine ⟨by decide, ?_⟩
  simp [immersions, ne_comm]

theorem personAlone (a b x y : Nat) :
    ((context2s3p1.drop 11).take 7 = ["מַטְבִּילִין", "מִגַּב", "לְגַב", "וּמֵחֲבוּרָה", "לַחֲבוּרָה", "בְיוֹם", "טוֹב:"] ∧
     (words.drop 20).take 11 = ["הָיָה", "אוֹכֵל", "עִם", "חֲבוּרָה", "זוֹ", "וְנִמְלָךְ", "לוֹכַל", "עִם", "חֲבוּרָה", "אֶחֶרֶת.", "טוֹבֵל."]) ∧
    (immersions a b x y = (false,true) ↔ a = b ∧ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  simp [immersions]

end Talmud.ChangingTaskOrDiningCompany
