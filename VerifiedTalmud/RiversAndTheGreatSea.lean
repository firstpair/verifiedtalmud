import VerifiedTalmud.Catalog
/-! 8a:3–5. The flags mark a river inside the Land, a place in the sea opposite the Land, and the view of Rabbi Yehuda. On the rivers of the Land everyone agrees. Rabbi Yehuda (the Tanna, Rabbi Yehuda bar Il’ai) holds that whatever lies opposite the Land is like the Land; on the Rabbis’ view it is not. The dispute is only there. -/
namespace Talmud.RiversAndTheGreatSea
open Catalog

def paragraph3 : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "בנהרות", "דארץ", "ישראל", "דכולי", "עלמא", "לא", "פליגי", "אלא", "כי", "פליגי", "בים", "הגדול"]
def paragraph4 : List String := ["דתניא", "איזהו", "ארץ", "ואיזהו", "חוצה", "לארץ", "כל", "ששופע", "ויורד", "מטורי", "אמנון", "ולפנים", "ארץ", "ישראל", "מטורי", "אמנון", "ולחוץ", "חוצה", "לארץ", "הנסין", "שבים", "רואין", "אותן", "כאילו", "חוט", "מתוח", "עליהם", "מטורי", "אמנון", "עד", "נחל", "מצרים", "מן", "החוט", "ולפנים", "א\"י", "מן", "החוט", "ולחוץ", "חו\"ל"]
def paragraph5 : List String := ["רבי", "יהודה", "אומר", "כל", "שכנגד", "ארץ", "ישראל", "הרי", "הוא", "כא\"י", "שנאמר", "(במדבר", "לד,", "ו)", "וגבול", "ים", "והיה", "לכם", "הים", "הגדול", "וגבול", "זה", "יהיה", "לכם", "גבול", "ים"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev countsAsLand (inlandRiver oppositeTheLand followsYehuda : Bool) : Bool := inlandRiver || (oppositeTheLand && followsYehuda)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 57).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (o y : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 7 = ["בנהרות", "דארץ", "ישראל", "דכולי", "עלמא", "לא", "פליגי"]) ∧
    (countsAsLand true o y = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 60).take 6 = ["כל", "שכנגד", "ארץ", "ישראל", "הרי", "הוא"]) ∧
    (countsAsLand false true y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.RiversAndTheGreatSea
