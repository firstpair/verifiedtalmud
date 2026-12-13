import VerifiedTalmud.Catalog
/-! 4:1:7. For the case requiring a fresh inquiry in Rabbi Yona’s discussion, the two routes are tithing or asking again. Only the absence of both leaves eating barred by this test. In the case distinguished by who made the initial inquiry, a new answer changes the outcome only if the produce has not already been tithed. -/
namespace Talmud.RenewedInquiryOnShabbat
open Catalog

def words : List String := ["שָׁאֲלוֹ", "שַׁבָּת", "הָרִאשׁוֹנָה", "וְלֹא", "בָא", "הַשְּׁנִיָיה", "לֹא", "יֹאכַל", "עַד", "שֶׁיְּעַשֵּׂר", "אוֹ", "עַד", "שֶׁיִּשְׁאָלֶנּוּ.", "וְלֹא", "כְבָר", "שָׁאֲלוֹ.", "אָמַר", "רִבִּי", "יוֹנָה", "תַּמָּן", "בְּהַהוּא", "דְּשָׁאַל", "עַל", "נַפְשֵׁיהּ.", "בְּרַם", "הָכָא", "בְּהַהוּא", "דְשָׁאַל", "חוֹרָן", "עָלוֹי."]

def proceed (tithed askedAgain : Bool) := tithed || askedAgain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 17).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (t a : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 5).take 8 = ["הַשְּׁנִיָיה", "לֹא", "יֹאכַל", "עַד", "שֶׁיְּעַשֵּׂר", "אוֹ", "עַד", "שֶׁיִּשְׁאָלֶנּוּ."] ∧
     (words.drop 16).take 3 = ["אָמַר", "רִבִּי", "יוֹנָה"]) ∧
    (proceed t a = false ↔ t = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 8).take 5 = ["עַד", "שֶׁיְּעַשֵּׂר", "אוֹ", "עַד", "שֶׁיִּשְׁאָלֶנּוּ."] ∧
     (words.drop 26).take 4 = ["בְּהַהוּא", "דְשָׁאַל", "חוֹרָן", "עָלוֹי."]) ∧
    (proceed t true ≠ proceed t false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.RenewedInquiryOnShabbat
