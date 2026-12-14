import VerifiedTalmud.Catalog
/-! 4a:1–3. A true flag marks the giver the baraita speaks of. The objection is raised against Rabbi Yitzḥak’s reading of the verse. The two sources speak of different givers. -/
namespace Talmud.CharityForMySons
open Catalog

def paragraph1 : List String := ["(עזרא", "ו,", "ט)", "ומה", "חשחן", "ובני", "תורין", "ודכרין", "ואמרין", "לעלון", "לאלה", "שמיא", "חנטין", "מלח", "חמר", "ומשח", "כמאמר", "כהניא", "די", "בירושלם", "להוא", "מתיהב", "להם", "יום", "ביום", "די", "לא", "שלו", "אמר", "לו", "רבי", "יצחק", "רבי", "מטונך", "די", "להון", "מהקרבין", "ניחוחין", "לאלה", "שמיא", "ומצלין", "לחיי", "מלכא", "ובנוהי"]
def paragraph2 : List String := ["ומאן", "דעבד", "הכי", "לאו", "מעליותא", "היא", "והתניא", "האומר", "סלע", "זו", "לצדקה", "בשביל", "שיחיו", "בני", "ובשביל", "שאזכה", "בה", "לחיי", "העולם", "הבא", "הרי", "זה", "צדיק", "גמור"]
def paragraph3 : List String := ["לא", "קשיא", "כאן", "בישראל", "כאן", "בעובדי", "כוכבים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev fullyRighteous (israelite : Bool) := israelite

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 30).take 2 = ["רבי", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 51).take 7 = ["האומר", "סלע", "זו", "לצדקה", "בשביל", "שיחיו", "בני"] ∧
     (words.drop 64).take 4 = ["הרי", "זה", "צדיק", "גמור"]) ∧
    (fullyRighteous true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 68).take 7 = ["לא", "קשיא", "כאן", "בישראל", "כאן", "בעובדי", "כוכבים"]) ∧
    (fullyRighteous a ≠ fullyRighteous b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CharityForMySons
