import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 4:1:7. Read the wine clause as qualifying the preceding requirement. This concerns the meal as a trigger for tithing, independently of other ways of incurring liability. The final question is left open here. Compare the two possible tests when the intended meal never took place. -/
namespace Talmud.HalaphtaFieldMeal
open Catalog

def words : List String := ["בָּעֵי", "הֲוָה", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "כַּהֲנָא", "אָמַר", "רִבִּי", "יוֹנָה", "תַּנֵּי", "רִבִּי", "חֲלַפְתָּא", "בֶּן", "שָׁאוּל", "עָשָׂה", "הֵיסֵב", "בַּשָּׂדֶה", "טוֹבֵל.", "אִם", "לֹא", "הֵיסַב", "אֵינוֹ", "טוֹבֵל.", "אִין", "הוּא", "הֵיסֵב", "שֶׁהוּא", "טוֹבֵל", "כָּל", "הֵיסֵב", "שֶׁיֵּשׁ", "בּוֹ", "יַיִן.", "קָצַב", "לְהֵיסֵב", "וְלֹא", "הֵיסַב."]

abbrev meal (reclined wine : Bool) := reclined = true ∧ wine = true

def inPassage (p : Person) : Bool :=
  if p = «rebbi-halaphta-b-shal» then decide ((words.drop 11).take 1 = ["חֲלַפְתָּא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 2).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «kahana-field-meal» then decide ((words.drop 4).take 2 = ["בְשֵׁם", "כַּהֲנָא"]) else
  if p = «rabbi-yonah» then decide ((words.drop 7).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (reclined : Bool) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «kahana-field-meal» = true ∧
     participant «rabbi-yonah» = true) ∧
    ((inPassage «rebbi-halaphta-b-shal» = true ∧
     (words.drop 14).take 4 = ["עָשָׂה", "הֵיסֵב", "בַּשָּׂדֶה", "טוֹבֵל."] ∧
     (words.drop 18).take 5 = ["אִם", "לֹא", "הֵיסַב", "אֵינוֹ", "טוֹבֵל."] ∧
     (words.drop 28).take 5 = ["כָּל", "הֵיסֵב", "שֶׁיֵּשׁ", "בּוֹ", "יַיִן."]) ∧
    ((meal reclined true ∧ ¬ meal reclined false) ↔ reclined = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases reclined <;> decide

theorem consequence (planned wine : Bool) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «kahana-field-meal» = true ∧
     participant «rabbi-yonah» = true) ∧
    ((inPassage «rebbi-halaphta-b-shal» = true ∧
     (words.drop 28).take 5 = ["כָּל", "הֵיסֵב", "שֶׁיֵּשׁ", "בּוֹ", "יַיִן."] ∧
     (words.drop 33).take 4 = ["קָצַב", "לְהֵיסֵב", "וְלֹא", "הֵיסַב."]) ∧
    ((meal planned wine ∧ ¬ meal false wine) ↔ planned = true ∧ wine = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases planned <;> cases wine <;> decide

end Talmud.HalaphtaFieldMeal
