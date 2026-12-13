import VerifiedTalmud.Catalog
/-! 15:1:6. For these examples, contrast a denial of any marriage with a complaint over the unpaid marriage settlement. In the absence of a demand for divorce, only the latter combination qualifies. Compare the two examples with a rule that separately recognizes an explicit request for divorce. It adds a case only where the payment dispute criterion did not already apply. -/
namespace Talmud.HiyyaAndTheTwoStatementsOfEstrangement
open Catalog

def words : List String := ["אֵי", "זוֹ", "הִיא", "קְטָטָה.", "רִבִּי", "בָּא", "בְשֵׁם", "רַב", "חִיָיה", "בַּר", "אַשִּׁי.", "לֹא", "קִידַּשְׁתָּנִי", "וְלֹא", "גֵירַשְׁתָּנִי", "וְלֹא", "הָיִיתִי", "אִשְׁתְּךָ", "מִיָּמַיי.", "אֵין", "זֶה", "קְטָטָה.", "קִידַּשְׁתָּנִי", "וְגֵירַשְׁתָּנִי", "אֶלָּא", "שֶׁלֹּא", "נָתַתָּה", "לִי", "כְּתוּבָתִי.", "הֲרֵי", "זֶה", "קְטָטָה.", "אָמְרָהּ", "רִבִּי", "בָּא", "קוֹמֵי", "רִבִּי", "חִיָיה", "בַּר", "אַבָּא.", "אָמַר", "לֵיהּ.", "בְּנִי.", "אֶלָּא", "אֲפִילוּ", "הִיא", "תוֹבַעַת", "בְּוַדַּאי", "לְהִתְגָּרֵשׁ."]

def grievance (bond disputedPayment divorceRequest : Bool) := (bond && disputedPayment) || divorceRequest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 37).take 3 = ["חִיָיה", "בַּר", "אַבָּא."]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 7).take 4 = ["רַב", "חִיָיה", "בַּר", "אַשִּׁי."]) else
  false

theorem textualCase (b d : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     (words.drop 11).take 4 = ["לֹא", "קִידַּשְׁתָּנִי", "וְלֹא", "גֵירַשְׁתָּנִי"] ∧
     (words.drop 19).take 3 = ["אֵין", "זֶה", "קְטָטָה."] ∧
     (words.drop 25).take 4 = ["שֶׁלֹּא", "נָתַתָּה", "לִי", "כְּתוּבָתִי."] ∧
     (words.drop 29).take 3 = ["הֲרֵי", "זֶה", "קְטָטָה."]) ∧
    (grievance b d false = true ↔ b = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (b d r : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     (words.drop 36).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "אַבָּא."] ∧
     (words.drop 44).take 5 = ["אֲפִילוּ", "הִיא", "תוֹבַעַת", "בְּוַדַּאי", "לְהִתְגָּרֵשׁ."]) ∧
    (grievance b d r ≠ grievance b d false ↔ r = true ∧ (b = false ∨ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> cases r <;> decide

end Talmud.HiyyaAndTheTwoStatementsOfEstrangement
