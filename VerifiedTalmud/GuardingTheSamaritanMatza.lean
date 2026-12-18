import VerifiedTalmud.Catalog
/-! 4a:11–14. Assume this practice has been embraced under Rabban Shimon ben Gamliel’s rule and take care to include guarding. The opening teaching affirms both eating and fulfillment. The anonymous teaching accepts guarding. Rabbi Elazar denies expertise and also prohibits eating. Even granting edibility for argument, missing guarding defeats fulfillment. -/
namespace Talmud.GuardingTheSamaritanMatza
open Catalog

def paragraph11 : List String := ["ואחזוק", "ולא", "אחזוק", "בדלא", "כתיבא", "תנאי", "היא", "דתניא", "מצת", "כותי", "מותרת", "ואדם", "יוצא", "בה", "ידי", "חובתו", "בפסח"]
def paragraph12 : List String := ["ר\"א", "אוסר", "לפי", "שאין", "בקיאין", "בדקדוקי", "מצות", "כישראל"]
def paragraph13 : List String := ["רשב\"ג", "אומר", "כל", "מצוה", "שהחזיקו", "בה", "כותים", "הרבה", "מדקדקין", "בה", "יותר", "מישראל"]
def paragraph14 : List String := ["אמר", "מר", "מצת", "כותי", "מותרת", "ואדם", "יוצא", "בה", "ידי", "חובתו", "בפסח", "פשיטא", "מהו", "דתימא", "לא", "בקיאי", "בשימור", "קמ\"ל", "ר\"א", "אוסר", "לפי", "שאין", "בקיאין", "בדקדוקי", "מצות", "קסבר", "לא", "בקיאי", "בשימור"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev fulfills1288 (edible guarded : Bool) := edible = true ∧ guarded = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 17).take 1 = ["ר\"א"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 25).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 8).take 9 = ["מצת", "כותי", "מותרת", "ואדם", "יוצא", "בה", "ידי", "חובתו", "בפסח"] ∧
     (words.drop 27).take 10 = ["כל", "מצוה", "שהחזיקו", "בה", "כותים", "הרבה", "מדקדקין", "בה", "יותר", "מישראל"]) ∧
    (fulfills1288 true true ∧ ¬ fulfills1288 true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 51).take 4 = ["לא", "בקיאי", "בשימור", "קמ\"ל"] ∧
     (words.drop 62).take 4 = ["קסבר", "לא", "בקיאי", "בשימור"]) ∧
    (¬ fulfills1288 e false ∧ (fulfills1288 e true ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.GuardingTheSamaritanMatza
