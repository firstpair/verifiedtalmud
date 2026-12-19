import VerifiedTalmud.Catalog
/-! 8:9:3. Within the stated post-divorce rule assign departure to the nonowner. For joint ownership the wife would move unless separate exits can be arranged. For a betrothal, flag the priestly case and the Judean practice. A levirate declaration followed by release is described as incomplete and is outside those extensions. -/
namespace Talmud.CourtyardAfterDivorce
open Catalog

def words : List String := ["הַמְגָרֵשׁ", "אֶת", "אִשְׁתּוֹ", "לֹא", "תִדּוֹר", "עִמּוֹ", "לֹא", "בְאוֹתָהּ", "חָצֵר", "וְלֹא", "בְאוֹתוֹ", "מָקוֹם.", "אִם", "הָיְתָה", "חָצֵר", "שֶׁלָּאִשָּׁה", "אִישׁ", "מְפַנֶּה.", "וְשֶׁלָּאִישׁ", "אִשָּׁה", "מְפַנָּה.", "שֶׁלִּשְׁנֵיהֶן", "מִי", "מְפַנֶּה", "מִפְּנֵי", "מִי.", "אִשָּׁה", "מִפְּנֵי", "אִישׁ.", "וְאִם", "יְכוֹלִין", "הֵן", "זֶה", "פוֹתֵחַ", "לְכָאן", "וְזֶה", "פוֹתֵחַ", "לְכָאן.", "בַּמֶּה", "דְבָרִים", "אֲמוּרִים.", "בִּזְמַן", "שֶׁנִּשְּׂאוּ.", "הָא", "לֹא", "נִישְׂאוּ", "לֹא.", "וּבְכוֹהֶנֶת", "אֲפִילוּ", "לֹא", "נִישְׂאוּ.", "וְהָאֲרוּסָה", "שֶׁבִּיהוּדָה", "כִנְשׂוּאָה", "הִיא.", "הַחוֹלֵץ", "לִיבִמְתּוֹ", "אַף", "עַל", "פִּי", "שֶׁעָשָׂה", "מַאֲמָר", "הֲרֵי", "זֶה", "לֹא", "יְפַנֶּה.", "שֶׁאֵין", "מַאֲמָר", "קוֹנֶה", "קִנְיָין", "גָּמוּר."]

inductive Title where
  | hers | his | shared
  deriving DecidableEq
inductive Moves where
  | husband | wife | neither
  deriving DecidableEq
def vacates (t : Title) (exits : Bool) :=
  match t with
  | .hers => Moves.husband
  | .his => .wife
  | .shared => if exits then .neither else .wife
def separation (married priest judaea : Bool) := married || priest || judaea

theorem textualCase (t : Title) :
    ((words.drop 12).take 6 = ["אִם", "הָיְתָה", "חָצֵר", "שֶׁלָּאִשָּׁה", "אִישׁ", "מְפַנֶּה."] ∧
     (words.drop 18).take 3 = ["וְשֶׁלָּאִישׁ", "אִשָּׁה", "מְפַנָּה."] ∧
     (words.drop 21).take 5 = ["שֶׁלִּשְׁנֵיהֶן", "מִי", "מְפַנֶּה", "מִפְּנֵי", "מִי."] ∧
     (words.drop 32).take 6 = ["זֶה", "פוֹתֵחַ", "לְכָאן", "וְזֶה", "פוֹתֵחַ", "לְכָאן."]) ∧
    (vacates t true ≠ vacates t false ↔ t = .shared) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (p j : Bool) :
    ((words.drop 41).take 2 = ["בִּזְמַן", "שֶׁנִּשְּׂאוּ."] ∧
     (words.drop 47).take 4 = ["וּבְכוֹהֶנֶת", "אֲפִילוּ", "לֹא", "נִישְׂאוּ."] ∧
     (words.drop 51).take 4 = ["וְהָאֲרוּסָה", "שֶׁבִּיהוּדָה", "כִנְשׂוּאָה", "הִיא."] ∧
     (words.drop 66).take 5 = ["שֶׁאֵין", "מַאֲמָר", "קוֹנֶה", "קִנְיָין", "גָּמוּר."]) ∧
    ((separation false p j = true ↔ p = true ∨ j = true) ∧ separation false false false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases j <;> decide

end Talmud.CourtyardAfterDivorce
