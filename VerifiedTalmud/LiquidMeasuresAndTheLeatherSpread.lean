import VerifiedTalmud.Catalog
/-! 57b:8–10. They agree about dry measures and differ about liquid measures. Kneading on a leather spread avoids the kneading trough, which is a vessel for liquids. -/
namespace Talmud.LiquidMeasuresAndTheLeatherSpread
open Catalog

def paragraph8 : List String := ["לימא", "נמי", "ר'", "עקיבא", "ואחד", "מתלמידי", "ר'", "ישמעאל", "אמרו", "דבר", "אחד", "ומנו", "רבי", "יונתן", "משום", "דלא", "שוו", "במדת", "לח", "להדדי"]
def paragraph9 : List String := ["א\"ל", "רב", "פפא", "לאביי", "והא", "איכא", "ביסא", "דלח", "הוא", "א\"ל", "כגון", "שלש", "על", "גבי", "קטבליא"]
def paragraph10 : List String := ["אי", "הכי", "דקאמר", "ליה", "רבי", "יונתן", "תדע", "לך", "שהרי", "אינה", "מקדשת", "לימא", "ליה", "כגון", "דכיילא", "בעשרון", "דחול"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev sameTeaching (dryAgree liquidAgree : Bool) := dryAgree && liquidAgree
abbrev consecratedAtKneading (liquidVessel onLeatherSpread : Bool) := liquidVessel && !onLeatherSpread

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 3).take 3 = ["עקיבא", "ואחד", "מתלמידי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 7).take 4 = ["ישמעאל", "אמרו", "דבר", "אחד"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 11).take 3 = ["ומנו", "רבי", "יונתן"]) else
  if p = «rav-pappa» then decide ((words.drop 21).take 3 = ["רב", "פפא", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 23).take 3 = ["לאביי", "והא", "איכא"]) else
  false

theorem textualCase (d l : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 6 = ["משום", "דלא", "שוו", "במדת", "לח", "להדדי"]) ∧
    (sameTeaching d l = true ↔ d = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 30).take 5 = ["כגון", "שלש", "על", "גבי", "קטבליא"]) ∧
    (consecratedAtKneading v true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.LiquidMeasuresAndTheLeatherSpread
