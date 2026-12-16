import VerifiedTalmud.Catalog
/-! 25a:1–4. The baraita compares mourners to relatives for these observances without making them relatives. The independent duty for an upright person remains. This test covers the three grounds discussed here. -/
namespace Talmud.LikeRelativesOfTheScholar
open Catalog

def paragraph1 : List String := ["גמ׳", "ואפי'", "חכם", "והתניא", "חכם", "שמת", "הכל", "קרוביו"]
def paragraph2 : List String := ["הכל", "קרוביו", "סלקא", "דעתך", "אלא", "הכל", "כקרוביו", "הכל", "קורעין", "עליו", "והכל", "חולצין", "עליו", "והכל", "מברין", "עליו", "ברחבה", "לא", "צריכא", "דלאו", "חכם", "הוא"]
def paragraph3 : List String := ["ואי", "אדם", "כשר", "הוא", "חיובי", "מיחייב", "למיקרע", "דתניא", "מפני", "מה", "בניו", "ובנותיו", "של", "אדם", "מתים", "כשהן", "קטנים", "כדי", "שיבכה", "ויתאבל", "על", "אדם", "כשר"]
def paragraph4 : List String := ["יבכה", "ויתאבל", "ערבונא", "קא", "שקיל", "מיניה", "אלא", "מפני", "שלא", "בכה", "והתאבל", "על", "אדם", "כשר", "שכל", "הבוכה", "ומתאבל", "על", "אדם", "כשר", "מוחלין", "לו", "על", "כל", "עונותיו", "בשביל", "כבוד", "שעשה", "לו", "דלאו", "אדם", "כשר", "הוא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev duty327 (relative scholar upright : Bool) := relative || scholar || upright

theorem textualCase (r u : Bool) :
    ((words.drop 4).take 4 = ["חכם", "שמת", "הכל", "קרוביו"] ∧
     (words.drop 12).take 6 = ["אלא", "הכל", "כקרוביו", "הכל", "קורעין", "עליו"]) ∧
    (duty327 r true u = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases u <;> decide

theorem consequence (u : Bool) :
    ((words.drop 30).take 7 = ["ואי", "אדם", "כשר", "הוא", "חיובי", "מיחייב", "למיקרע"] ∧
     (words.drop 82).take 4 = ["דלאו", "אדם", "כשר", "הוא"]) ∧
    (duty327 false false u = false ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.LikeRelativesOfTheScholar
