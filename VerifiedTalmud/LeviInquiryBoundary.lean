import VerifiedTalmud.Catalog
/-! 2:1:12. Within the two periods distinguished by Levi, withholding inquiry marks the period before creation. Under this reading two questions receive different treatment exactly when their periods differ. -/
namespace Talmud.LeviInquiryBoundary
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "הַמִּתְכַּבֵּד", "בַּקָּלוֹן", "חֲבֵירוֹ", "אֵין", "לוֹ", "חֶלֶק", "לְעוֹלָם", "הַבָּא.", "הַמִּתְכַּבֵּד", "בִּכְבוֹד", "חַי", "הָעוֹלָמִים", "לֹא", "כָל", "שֶׁכֵּן.", "מַּה", "כְתִיב", "בַּתְרֵיהּ.", "מָה", "רַב", "טוּבְךָ", "אֲשֶׁר", "צָפַנְתָּ", "לִּירֵיאֶיךָ.", "אַל", "יְהִי", "לוֹ", "בְּמָה", "רַב", "טוּבְךָ.", "אָמַר", "רִבִּי", "לֵוִי.", "כָּתוּב", "כְּבוֹד", "אֱלֹהִים", "הַסְתֵּר", "דָּבָר", "וגו׳.", "כְּבֹד", "אֱלֹהִים", "הַסְתֵּר", "דָּבָר", "עַד", "שֶׁלֹּא", "נִבְרָא", "הָעוֹלָם.", "כְּבוֹד", "מְלָכִים", "חֲקוֹר", "דָּבָר.", "מִשֶּׁנִּבְרָא", "הָעוֹלָם.", "אָמַר", "רִבִּי", "לֵוִי.", "כָּתוּב", "הֲזֹאת", "יָדַעְתָּ", "מִנִּי", "עַד.", "אֲבָל", "אַתְּ", "מִנִּי", "שִׂים", "אָדָם", "עֲלֵי", "אָרֶץ."]

abbrev investigate (beforeCreation : Bool) := !beforeCreation

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 37).take 1 = ["לֵוִי."]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 35).take 3 = ["אָמַר", "רִבִּי", "לֵוִי."] ∧
     (words.drop 44).take 8 = ["כְּבֹד", "אֱלֹהִים", "הַסְתֵּר", "דָּבָר", "עַד", "שֶׁלֹּא", "נִבְרָא", "הָעוֹלָם."]) ∧
    (investigate b = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b c : Bool) :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 52).take 6 = ["כְּבוֹד", "מְלָכִים", "חֲקוֹר", "דָּבָר.", "מִשֶּׁנִּבְרָא", "הָעוֹלָם."]) ∧
    (investigate b ≠ investigate c ↔ b ≠ c) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

end Talmud.LeviInquiryBoundary
