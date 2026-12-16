import VerifiedTalmud.Catalog
/-! 5:1:11. Each input records acquittal under one possible identification. Both alternatives must be considered. Only absence of acquittal under both alternatives defeats this particular ground for release. -/
namespace Talmud.AcquittalOnEitherIdentification
open Catalog

def words : List String := ["אֶת", "מֶה", "עָבַד.", "לִפְעוֹר", "אוֹ", "לְמֶרְקוּלִיס.", "בַּמֶּה", "עָבְדָהּ.", "בַּעֲבוֹדָתָהּ", "עָבְדָהּ", "אוֹ", "בַעֲבוֹדַת", "גָּבוֹהַּ.", "נִישְׁמְעִינָהּ", "מֵהָדָא.", "מַעֲשֶׂה", "שֶׁבָּאוּ", "שְׁנַיִם", "וְאָמְרוּ.", "רָאִינוּ", "זֶה", "עוֹבֵד", "עֲבוֹדָה", "זָרָה", "וְאֵין", "אָנוּ", "יוֹדְעִין", "פְּעוֹר", "הָיָה", "אוֹ", "מֶרְקוּלִיס", "הָיָה.", "דָּנִין", "אוֹתוֹ", "בִשְׁתֵּיהֶן", "וּבְאֵי", "זוֹ", "מִזְדַּכֶּה", "פוֹטְרִין", "אוֹתוֹ."]

abbrev release415 (peor mercury : Bool) := peor || mercury

theorem textualCase (a b : Bool) :
    ((words.drop 24).take 8 = ["וְאֵין", "אָנוּ", "יוֹדְעִין", "פְּעוֹר", "הָיָה", "אוֹ", "מֶרְקוּלִיס", "הָיָה."]) ∧
    (release415 a b = release415 b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 35).take 5 = ["וּבְאֵי", "זוֹ", "מִזְדַּכֶּה", "פוֹטְרִין", "אוֹתוֹ."]) ∧
    (release415 a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AcquittalOnEitherIdentification
