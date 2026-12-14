import VerifiedTalmud.Catalog
/-! 31b:9–10. Niddah, ḥalla and lighting the lamp are counted once each, three in all. The first flag marks the sin in the chambers of her womb, the second punishment there. Rabbi Yitzḥak reads measure for measure; the Galilean’s explanation before Rav Ḥisda covers ḥalla and the lamp. Plain Rabbi Yitzḥak is the catalog entry rabbi-yitzhak (the Amora). -/
namespace Talmud.ThreeSinsInChildbirth
open Catalog

def paragraph9 : List String := ["מתני׳", "על", "שלש", "עבירות", "נשים", "מתות", "בשעת", "לידתן", "על", "שאינן", "זהירות", "בנדה", "בחלה", "ובהדלקת", "הנר:"]
def paragraph10 : List String := ["גמ׳", "נדה", "מ\"ט", "א\"ר", "יצחק", "היא", "קלקלה", "בחדרי", "בטנה", "לפיכך", "תלקה", "בחדרי", "בטנה", "תינח", "נדה", "חלה", "והדלקת", "הנר", "מאי", "איכא", "למימר", "כדדרש", "ההוא", "גלילאה", "עליה", "דרב", "חסדא", "אמר", "הקב\"ה", "רביעית", "דם", "נתתי", "בכם", "על", "עסקי", "דם", "הזהרתי", "אתכם"]

def words : List String := paragraph9 ++ paragraph10
abbrev sins (niddah challah candle : Nat) : Nat := niddah + challah + candle
abbrev measureForMeasure (sinnedInWomb punishedInWomb : Bool) := !sinnedInWomb || punishedInWomb

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 18).take 2 = ["א\"ר", "יצחק"]) else
  if p = «rav-chisda» then decide ((words.drop 40).take 2 = ["דרב", "חסדא"]) else
  false

theorem textualCase (n c l : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 1).take 7 = ["על", "שלש", "עבירות", "נשים", "מתות", "בשעת", "לידתן"]) ∧
    (n = 1 → c = 1 → l = 1 → sins n c l = 3) := by
  refine ⟨by decide, ?_⟩
  unfold sins
  omega

theorem consequence (p : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 20).take 8 = ["היא", "קלקלה", "בחדרי", "בטנה", "לפיכך", "תלקה", "בחדרי", "בטנה"]) ∧
    (measureForMeasure true true = true ∧ measureForMeasure true false = false ∧ measureForMeasure false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThreeSinsInChildbirth
