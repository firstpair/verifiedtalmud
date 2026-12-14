import VerifiedTalmud.Catalog
/-! 77b:8–9. Rav Yehuda answers Rabbi Zeira that it follows the creation, darkness first and then light; the goats are the dark ones. It lives among the reeds; a hard antenna would break there and it would go blind, as Shmuel’s saying about blinding a grasshopper shows. -/
namespace Talmud.GoatsBeforeSheep
open Catalog

def paragraph8 : List String := ["רבי", "זירא", "אשכח", "לרב", "יהודה", "דהוה", "קאי", "אפיתחא", "דבי", "חמוה", "וחזייה", "דהוה", "בדיחא", "דעתיה", "ואי", "בעי", "מיניה", "כל", "חללי", "עלמא", "הוה", "אמר", "ליה", "א\"ל", "מ\"ט", "עיזי", "מסגן", "ברישא", "והדר", "אימרי", "א\"ל", "כברייתו", "של", "עולם", "דברישא", "חשוכא", "והדר", "נהורא", "מ\"ט", "הני", "מכסיין", "והני", "מגליין", "הני", "דמכסינן", "מינייהו", "מכסיין", "והני", "דלא", "מכסינן", "מינייהו", "מגליין", "מ\"ט", "גמלא", "זוטר", "גנובתיה", "משום", "דאכל", "כיסי", "מ\"ט", "תורא", "אריכא", "גנובתיה", "משום", "דדייר", "באגמי", "ובעי", "לכרכושי", "בקי"]
def paragraph9 : List String := ["מ\"ט", "קרנא", "דקמצא", "רכיכא", "משום", "דדיירא", "בחילפי", "ואי", "קשיא", "גדיא", "ומתעוורא", "דאמר", "שמואל", "האי", "מאן", "דבעי", "דליסמיה", "לקמצא", "לשלופינהו", "לקרני'", "מ\"ט", "האי", "תימרא", "דתרנגולתא", "מדלי", "לעילא", "דדיירי", "אדפי", "ואי", "עייל", "קטרא", "מתעוורא", "דשא", "דרך", "שם", "דרגא", "דרך", "גג", "מתכוליתא", "מתי", "תכלה", "דא", "ביתא", "בא", "ואיתיב", "בה", "ביקתא", "בי", "עקתא"]

def words : List String := paragraph8 ++ paragraph9
abbrev leads (isGoat darkFirst : Bool) := isGoat == darkFirst
abbrev blinded (antennaHard breaksInGrass : Bool) := antennaHard && breaksInGrass

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["רבי", "זירא", "אשכח"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 2 = ["לרב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 80).take 2 = ["דאמר", "שמואל"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 31).take 7 = ["כברייתו", "של", "עולם", "דברישא", "חשוכא", "והדר", "נהורא"]) ∧
    (leads g true = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (h b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 73).take 7 = ["משום", "דדיירא", "בחילפי", "ואי", "קשיא", "גדיא", "ומתעוורא"]) ∧
    (blinded h b = true ↔ h = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases b <;> decide

end Talmud.GoatsBeforeSheep
