import VerifiedTalmud.Catalog
/-! 53a:1–3. The flags mark a transfer of inheritance and an ordinance of the Sages, such as the dowry taught in the name of Rabbi Shimon ben Yoḥai. The flags mark entering the house and urging him. The reply counts entering alone as pressure. -/
namespace Talmud.EnteringIsPressing
open Catalog

def paragraph1 : List String := ["חזייה", "דלא", "הוה", "ניחא", "ליה", "אמר", "ליה", "מאי", "דעתיך", "משום", "דאמר", "ליה", "שמואל", "לרב", "יהודה", "שיננא", "לא", "תיהוי", "בעבורי", "אחסנתא", "אפילו", "מברא", "בישא", "לברא", "טבא", "דלא", "ידיעא", "מאי", "זרעא", "נפיק", "מיניה", "וכל", "שכן", "מברא", "לברתא"]
def paragraph2 : List String := ["האי", "נמי", "תקנתא", "דרבנן", "היא", "דאמר", "רבי", "יוחנן", "משום", "ר'", "שמעון", "בן", "יוחי", "אמר", "ליה", "ה\"מ", "מדעתיה", "לעשוייה", "נמי", "א\"ל", "אטו", "מי", "קאמינא", "לך", "דעול", "ועשייה", "עול", "ולא", "תעשייה", "קאמינא", "אמר", "ליה", "מעלאי", "דידי", "היינו", "עשייה"]
def paragraph3 : List String := ["אכפייה", "ועול", "אישתיק", "ויתיב", "סבר", "ההוא", "מירתח", "רתח", "כתביה", "לכל", "מאי", "דהוה", "ליה", "לסוף", "אמר", "ליה", "השתא", "נמי", "לא", "מישתעי", "מר", "חיי", "דמר", "לא", "שביקי", "מידי", "לנפשאי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev toAvoid (transfersInheritance ordinanceOfSages : Bool) := transfersInheritance && !ordinanceOfSages
abbrev presses (enters urges : Bool) := enters || urges

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 4 = ["ליה", "שמואל", "לרב", "יהודה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 13).take 3 = ["לרב", "יהודה", "שיננא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 42).take 2 = ["יוחנן", "משום"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 45).take 3 = ["שמעון", "בן", "יוחי"]) else
  false

theorem textualCase (t o : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 4 = ["לא", "תיהוי", "בעבורי", "אחסנתא"] ∧
     (words.drop 37).take 3 = ["תקנתא", "דרבנן", "היא"]) ∧
    (toAvoid t o = true ↔ (t = true ∧ o = false)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases o <;> decide

theorem consequence (e u : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 67).take 4 = ["מעלאי", "דידי", "היינו", "עשייה"]) ∧
    (presses e u = false ↔ (e = false ∧ u = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases u <;> decide

end Talmud.EnteringIsPressing
