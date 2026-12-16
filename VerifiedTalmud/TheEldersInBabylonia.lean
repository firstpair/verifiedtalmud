import VerifiedTalmud.Catalog
/-! 8a:6–7. The model records the explanations offered in this exchange. Outside the land the new explanation invokes both early and late synagogue attendance. Rabbi Yehoshua ben Levi recommends both times. Rabbi Aḥa links regular attendance with the promise of life. This comparison makes no medical prediction. -/
namespace Talmud.TheEldersInBabylonia
open Catalog

def paragraph6 : List String := ["אמרו", "ליה", "לר'", "יוחנן", "איכא", "סבי", "בבבל", "תמה", "ואמר", "(דברים", "יא,", "כא)", "למען", "ירבו", "ימיכם", "וימי", "בניכם", "על", "האדמה", "כתיב", "אבל", "בחוצה", "לארץ", "לא", "כיון", "דאמרי", "ליה", "מקדמי", "ומחשכי", "לבי", "כנישתא", "אמר", "היינו", "דאהני", "להו"]
def paragraph7 : List String := ["כדאמר", "ר'", "יהושע", "בן", "לוי", "לבניה", "קדימו", "וחשיכו", "ועיילו", "לבי", "כנישתא", "כי", "היכי", "דתורכו", "חיי", "א\"ר", "אחא", "ברבי", "חנינא", "מאי", "קרא", "(משלי", "ח,", "לד)", "אשרי", "אדם", "שומע", "לי", "לשקד", "על", "דלתותי", "יום", "יום", "לשמור", "מזוזת", "פתחי", "וכתיב", "בתריה", "כי", "מוצאי", "מצא", "חיים."]

def words : List String := paragraph6 ++ paragraph7
abbrev account110 (inLand early late : Bool) := inLand || (early && late)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["לר'", "יוחנן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 36).take 4 = ["ר'", "יהושע", "בן", "לוי"]) else
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((words.drop 50).take 4 = ["א\"ר", "אחא", "ברבי", "חנינא"]) else
  false

theorem textualCase (e l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     (words.drop 4).take 3 = ["איכא", "סבי", "בבבל"] ∧
     (words.drop 27).take 4 = ["מקדמי", "ומחשכי", "לבי", "כנישתא"]) ∧
    (account110 false e l = true ↔ e = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases l <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     (words.drop 41).take 5 = ["קדימו", "וחשיכו", "ועיילו", "לבי", "כנישתא"] ∧
     (words.drop 73).take 4 = ["כי", "מוצאי", "מצא", "חיים."]) ∧
    (account110 false true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheEldersInBabylonia
