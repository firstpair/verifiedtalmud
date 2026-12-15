import VerifiedTalmud.Catalog
/-! 57b:6–8. The first flag marks growth that exceeds the original onions, the second a case where the inference would be lenient. Rabbi Ammi cites Rabbi Yitzḥak in the name of Rabbi Yoḥanan: the whole crop is tithed, so the growth outweighs the original. Plain Rabbi Yitzḥak citing Rabbi Yoḥanan is taken to be rabbi-yitzhak. The flags are as before. The litra ruling is a stringency; it does not show that growth neutralizes a prohibition in a lenient case, so the Gemara turns to a baraita of Rabbi Shimon (taken to be Rabbi Shimon bar Yoḥai). -/
namespace Talmud.OnionsTithedByTheWholeCrop
open Catalog

def paragraph6 : List String := ["הדר", "אתא", "לקמיה", "דר'", "אמי", "ופשיט", "ליה", "מן", "הדא", "דאמר", "ר'", "יצחק", "אמר", "ר'", "יוחנן", "ליטרא", "בצלים", "שתיקנה", "וזרעה", "מתעשרת", "לפי", "כולה", "אלמא", "אותן", "גידולין", "מבטלין", "עיקר"]
def paragraph7 : List String := ["דלמא", "לחומרא", "שאני"]
def paragraph8 : List String := ["אלא", "מן", "הדא", "דתניא", "רבי", "שמעון", "אומר"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev provenBy (growthExceeds lenientCase : Bool) : Bool := growthExceeds && !lenientCase

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 3).take 2 = ["דר'", "אמי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["יוחנן", "ליטרא"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 11).take 2 = ["יצחק", "אמר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 34).take 3 = ["רבי", "שמעון", "אומר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 7 = ["ליטרא", "בצלים", "שתיקנה", "וזרעה", "מתעשרת", "לפי", "כולה"]) ∧
    (provenBy g false = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 27).take 3 = ["דלמא", "לחומרא", "שאני"]) ∧
    (provenBy g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.OnionsTithedByTheWholeCrop
